module

public import Wormholes.SpatialGluingConjugation
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialUnionEquivalence
public import Wormholes.SpatialOutwardConjugateUnion

/-!
# Conjugation and disjoint union

Both constructions have the universal property of the coproduct
of the conjugate regions. Their isomorphism respects all the
boundary maps and hence gives equality on bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired map_sum)

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
  {A B : Boundary.{w} Component} {M : E}

/-- Pass from conjugating a union to conjugating each label separately. -/
theorem ComponentMaps.conjugate_join (K : E ≌ E) (b : Component ⥤ Component) (componentFunctor : Component ⥤ E)
    (δ : b ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor) (x : ComponentMaps componentFunctor A M)
      (y : ComponentMaps componentFunctor B M) :
    pull componentFunctor (eqToHom (map_sum b A B))
      (join componentFunctor (conjugate K b componentFunctor δ x) (conjugate K b componentFunctor δ y)) =
      conjugate K b componentFunctor δ (join componentFunctor x y) := by
  let U := (Boundary.map b).obj (A.sum B)
  let V := ((Boundary.map b).obj A).sum ((Boundary.map b).obj B)
  have hi : ∀ i : U.Index, U.piece i = V.piece i := by
    rintro (i | i) <;> rfl
  have he : (show U ⟶ V from Boundary.pointwise U.piece V.piece (fun i => eqToHom (hi i))) =
      eqToHom (map_sum b A B) := Boundary.pointwise_eqToHom U.piece V.piece hi
  erw [← he]
  funext i
  rcases i with i | i
  · change componentFunctor.map (𝟙 (b.obj (A.piece i))) ≫ (conjugate K b componentFunctor δ x) i =
      (conjugate K b componentFunctor δ x) i
    erw [componentFunctor.map_id, Category.id_comp]
  · change componentFunctor.map (𝟙 (b.obj (B.piece i))) ≫ (conjugate K b componentFunctor δ y) i =
      (conjugate K b componentFunctor δ y) i
    erw [componentFunctor.map_id, Category.id_comp]

namespace Realization.RespectsConjugation

variable {regionData : Realization boundaryFunctor componentFunctor} {unionData : Union boundaryFunctor}
  {regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)}
  {K : E ≌ E} {δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor}

theorem conj_pair (hm : regionData.RespectsConjugation regionConjugation K δ) (hu : regionData.Unions unionData)
    (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B) :
    relabelBoundary (eqToHom (map_sum hermitianData.bar A B)) (regionConjugation.conj (unionData.pair x y)) =
      unionData.pair (regionConjugation.conj x) (regionConjugation.conj y) := by
  obtain ⟨M, a, hx⟩ := regionData.exists_outgoingRepresentative x
  obtain ⟨N, d, hy⟩ := regionData.exists_outgoingRepresentative y
  obtain ⟨p, hp⟩ := hu.pair hx hy
  obtain ⟨q, hq⟩ := hu.pair (hm.conj hx) (hm.conj hy)
  have h := (hm.conj hp).relabelBoundary _ _ (conjugate_join K hermitianData.bar componentFunctor δ _ _)
  rw [← post_conjugate, ← post_conjugate] at h
  have t := h.transport ((p.transfer K).compare q)
  rw [post_join, ← post_comp, ← post_comp] at t
  erw [(p.transfer K).compare_left q, (p.transfer K).compare_right q] at t
  exact t.eq hq

/-- The comparison of a mirrored union restricts to the sum of the two
prescribed boundary comparisons. -/
theorem conjugationDisjointUnion (hm : regionData.RespectsConjugation regionConjugation K δ)
    (hu : regionData.Unions unionData) : ConjugationDisjointUnion hermitianData.bar regionConjugation
    unionData := by
  intro P Q
  have h := hm.conj_pair hu (present P (𝟙 (boundaryFunctor.obj P))) (present Q (𝟙 (boundaryFunctor.obj Q)))
  have h₁ : paired (𝟙 (boundaryFunctor.obj P)) (𝟙 (boundaryFunctor.obj Q)) = 𝟙 ((boundaryFunctor.obj P).sum
    (boundaryFunctor.obj Q)) :=
    Boundary.pair_id _ _
  rw [unionData.pair_present, h₁, Category.id_comp, regionConjugation.conj_present, relabelBoundary_present,
    regionConjugation.conj_present, regionConjugation.conj_present, unionData.pair_present,
    (Boundary.map hermitianData.bar).map_id, (Boundary.map hermitianData.bar).map_id,
    Category.id_comp, Category.id_comp, present_eq] at h
  obtain ⟨α, hα⟩ := h
  refine ⟨α, ?_⟩
  rw [← hα]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end Realization.RespectsConjugation

end Wormholes.Spatial.Germ.Outward
