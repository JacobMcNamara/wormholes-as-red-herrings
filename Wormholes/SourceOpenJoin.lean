module

public import Wormholes.SourceEmbeddingCover

/-!
# A smooth gluing diagram after restricting to neighborhoods

The two embeddings cover the joined manifold. Their exact overlap is
a neighborhood of the common boundary. The diagram only concerns smooth manifolds.
Local source data on these charts will be glued by stack descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {S X Y Z : Spacetime.{u} smoothModel}

structure OpenJoin (p : S ⟶ X) (q : S ⟶ Y)
    (D : Set S.space) (K : Set X.space) (L : Set Y.space) where
  ambient : Spacetime.{u} smoothModel
  leftOpen : Opens X.space
  rightOpen : Opens Y.space
  commonOpen : Opens S.space
  left : K ⊆ leftOpen
  right : L ⊆ rightOpen
  containsSubset : D ⊆ commonOpen
  leftRestriction : S.openPart commonOpen ⟶ X.openPart leftOpen
  rightRestriction : S.openPart commonOpen ⟶ Y.openPart rightOpen
  l_eq : leftRestriction ≫ X.incl leftOpen = S.incl commonOpen ≫ p
  r_eq : rightRestriction ≫ Y.incl rightOpen = S.incl commonOpen ≫ q
  leftEmbedding : X.openPart leftOpen ⟶ ambient
  rightEmbedding : Y.openPart rightOpen ⟶ ambient
  hi : Function.Injective leftEmbedding.toFun
  hj : Function.Injective rightEmbedding.toFun
  cover : ∀ x : ambient.space, x ∈ Set.range leftEmbedding.toFun ∨ x ∈ Set.range rightEmbedding.toFun
  commute : leftRestriction ≫ leftEmbedding = rightRestriction ≫ rightEmbedding
  meet : ∀ x y, leftEmbedding x = rightEmbedding y → ∃ z, leftRestriction z = x ∧ rightRestriction z = y

namespace OpenJoin

variable {p : S ⟶ X} {q : S ⟶ Y}
  {D : Set S.space} {K : Set X.space} {L : Set Y.space}

variable (a : OpenJoin p q D K L)

theorem leftRestriction_injective (hp : Function.Injective p.toFun) : Function.Injective a.leftRestriction.toFun := by
  intro x y e
  apply Subtype.ext
  apply hp
  have h : (S.incl a.commonOpen ≫ p) x = (S.incl a.commonOpen ≫ p) y := by
    rw [← a.l_eq, comp_apply, comp_apply, e]
  exact h

theorem pullback (hp : Function.Injective p.toFun) : IsPullback a.leftRestriction a.rightRestriction
    a.leftEmbedding a.rightEmbedding := by
  let _ := mono_of_injective a.leftRestriction (a.leftRestriction_injective hp)
  let _ := mono_of_injective a.rightEmbedding a.hj
  have aux (s : Limits.PullbackCone a.leftEmbedding a.rightEmbedding) :
      ∃ k : s.pt ⟶ S.openPart a.commonOpen, k ≫ a.leftRestriction = s.fst := by
    apply lift_of_range a.leftRestriction (a.leftRestriction_injective hp)
    intro x
    obtain ⟨z,h,_⟩ := a.meet (s.fst x) (s.snd x)
      (congrArg (fun f : s.pt ⟶ a.ambient => f x) s.condition)
    exact ⟨z,h⟩
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk a.commute
    (fun s => (aux s).choose) (fun s => (aux s).choose_spec) ?_ ?_)
  · intro s
    apply (cancel_mono a.rightEmbedding).mp
    rw [Category.assoc, ← a.commute, ← Category.assoc, (aux s).choose_spec, s.condition]
  · intro s k hk _
    exact (cancel_mono a.leftRestriction).mp (hk.trans (aux s).choose_spec.symm)

end OpenJoin

end Wormholes.Spatial.Germ.Spacetime
