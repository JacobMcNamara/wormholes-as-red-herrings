module

public import Wormholes.GluingElementsUnitary
public import Wormholes.GluingElementsExchange

/-!
# Compatibility of conjugation with composition

It suffices to check that conjugation commutes with contraction of
each matched pair. The construction also accepts compatibility with
gluing of two bordisms directly.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryFunctor

open CategoryTheory

universe w u v i

variable {Component : Type u} [Groupoid.{v} Component] {F : Boundary.{w} Component ⥤ Type i}
  {hermitianData : Boundary.HermitianData Component} {T : Tensor F} {A B X : Boundary.{w} Component}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

namespace PairGluing

open GluingDiagram

variable (S : PairGluing hermitianData T) (ρ : Reflection F (Boundary.map hermitianData.bar)) (hermitianLaws :
  hermitianData.HermitianLaws)

/-- The local condition on conjugation of the paired components. -/
def LocalCovariant : Prop :=
  ∀ {A U : Boundary.{w} Component} (x : F.obj (BoundaryBeforeGluing hermitianData A U)),
    ρ.conj.app A (S.gluePair A U x) =
      S.gluePair (conjugateBoundary A) (conjugateBoundary U) (F.map (conjugateBoundaryBeforeGluing
        hermitianLaws A U) (ρ.conj.app _ x))

theorem covariant_of_local (m : ρ.Monoidal T) (h : S.LocalCovariant ρ hermitianLaws) :
    S.Covariant ρ hermitianLaws := by
  intro A B X g f
  let e := exchangeOutputs B (hermitianData.dual A) X (hermitianData.dual B)
  have n : ρ.conj.app _ (F.map e (T.pair f g)) =
      F.map ((Boundary.map hermitianData.bar).map e) (ρ.conj.app _ (T.pair f g)) :=
    ρ.conj.naturality_apply e (T.pair f g)
  unfold Reflection.onArrow compose
  rw [h, ← S.natural (barMap hermitianData hermitianLaws A X) (𝟙 (conjugateBoundary B)), n,
    ← F.map_comp_apply, ← F.map_comp_apply, exchangeOutputs_bar,
    F.map_comp_apply, F.map_comp_apply, m, T.natural]

end PairGluing

end Wormholes.Spatial.Germ.Outward.BoundaryFunctor
