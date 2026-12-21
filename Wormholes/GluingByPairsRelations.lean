module

public import Wormholes.GluingByPairsAction

/-!
# Local relations in the category of gluing diagrams

The five local equations for contractions hold as equalities of
gluing diagrams before taking any action. These give the inverse construction
for the presentation by local operations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram

theorem rel_gluePair (p : BoundaryTest hermitianData) (a : p.Maps (BoundaryBeforeGluing hermitianData A U))
    (b : p.Maps A) :
    (gluePair hermitianData A U).rel p a b ↔ ∃ u, join p.componentFunctor b (p.asOutgoing u u) = a := by
  unfold gluePair
  rw [Decomposition.diagram_rel]
  change (∃ u : p.Maps U, pull p.componentFunctor (𝟙 _) (join p.componentFunctor b (p.asOutgoing u u)) = a) ↔ _
  simp only [pull_id]

theorem rel_split_gluePair (p : BoundaryTest hermitianData) (f : X ⟶ BoundaryBeforeGluing hermitianData A U)
    (x : p.Maps X) (a : p.Maps A) :
    ((reindex hermitianData f).seq (gluePair hermitianData A U)).rel p x a ↔
      ∃ u, pull p.componentFunctor f (join p.componentFunctor a (p.asOutgoing u u)) = x := by
  change (∃ y, pull p.componentFunctor f y = x ∧ (gluePair hermitianData A U).rel p y a) ↔ _
  simp only [rel_gluePair]
  constructor
  · rintro ⟨_, h, u, rfl⟩
    exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    exact ⟨_, h, u, rfl⟩

theorem split_gluePair (r : Decomposition hermitianData A B) :
    (reindex hermitianData r.split).seq (gluePair hermitianData B r.inside) = r.diagram := by
  ext p a b
  rw [rel_split_gluePair, Decomposition.diagram_rel]
  rfl

theorem pad_gluePair (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    (reindex hermitianData (pad hermitianData A)).seq (gluePair hermitianData A (Boundary.empty Component)) =
      reindex hermitianData (𝟙 A) := by
  have h : (Decomposition.reindex hermitianData (𝟙 A)).split = pad hermitianData A := Category.id_comp _
  ext p a b
  rw [← h]
  change ((reindex hermitianData _).seq (gluePair hermitianData A (Decomposition.reindex hermitianData
    (𝟙 A)).inside)).rel p a b ↔ _
  rw [split_gluePair, Decomposition.diagram_rel, Decomposition.rel_reindex]
  rfl

theorem blocks_gluePair (hermitianData : Boundary.HermitianData Component) (f : A ⟶ B) (g : U ⟶ V) :
    (reindex hermitianData (blocks hermitianData f g)).seq (gluePair hermitianData B V) =
      (gluePair hermitianData A U).seq (reindex hermitianData f) := by
  ext p x b
  rw [rel_split_gluePair]
  change _ ↔ ∃ a, (gluePair hermitianData A U).rel p x a ∧ pull p.componentFunctor f b = a
  rw [exists_eq_right', rel_gluePair]
  simp only [pull_blocks]
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨u,hu⟩
    exact ⟨pull p.componentFunctor (inv g) u, by rw [← pull_comp, IsIso.hom_inv_id, pull_id, hu]⟩

theorem reverse_gluePair (hermitianData : Boundary.HermitianData Component) (A U : Boundary.{w} Component) :
    (reindex hermitianData (flipBlock hermitianData A U)).seq (gluePair hermitianData A (hermitianData.dual
      U)) = gluePair hermitianData A U := by
  ext p x a
  rw [rel_split_gluePair, rel_gluePair]
  constructor
  · rintro ⟨v,hv⟩
    rw [← p.forgetArrowOfTime.in_out (A := U) v, pull_flipBlock] at hv
    exact ⟨_,hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨p.forgetArrowOfTime.incoming u, by rw [pull_flipBlock, hu]⟩

theorem merge_gluePair (hermitianData : Boundary.HermitianData Component) (A U V : Boundary.{w} Component) :
    (reindex hermitianData (merge hermitianData A U V)).seq (gluePair hermitianData A (U.sum V)) =
      (gluePair hermitianData (BoundaryBeforeGluing hermitianData A U) V).seq (gluePair hermitianData A U) := by
  ext p x a
  rw [rel_split_gluePair]
  change _ ↔ ∃ y, (gluePair hermitianData (BoundaryBeforeGluing hermitianData A U) V).rel p x y ∧
    (gluePair hermitianData A U).rel p y a
  simp only [rel_gluePair]
  constructor
  · rintro ⟨z,h⟩
    rw [← join_split p.componentFunctor z, pull_merge] at h
    exact ⟨_, ⟨_,h⟩, _,rfl⟩
  · rintro ⟨_, ⟨v,h⟩, u, rfl⟩
    exact ⟨join p.componentFunctor u v, by rw [pull_merge,h]⟩

theorem isolate_gluePair (hermitianData : Boundary.HermitianData Component) (A B U : Boundary.{w} Component) :
    (reindex hermitianData (isolate hermitianData A B U)).seq (gluePair hermitianData (A.sum B) U) =
      (reindex hermitianData (𝟙 A)).tensor (gluePair hermitianData B U) := by
  ext p x y
  induction x using p.cases_pair with
  | h a v =>
    induction y using p.cases_pair with
    | h b z =>
      rw [rel_split_gluePair]
      change _ ↔ pull p.componentFunctor (𝟙 A) b = a ∧ (gluePair hermitianData B U).rel p v z
      simp only [pull_isolate, join_eq, pull_id, rel_gluePair]
      exact exists_and_left

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
