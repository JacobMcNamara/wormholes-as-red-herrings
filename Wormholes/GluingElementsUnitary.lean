module

public import Wormholes.GluingElementsComposition
public import Wormholes.UnitaryBordism

/-!
# From a set-valued functor on boundaries to a unitary bordism category

The elements of F(B ⊔ A^∨) represent bordisms A → B. Compatibility
of conjugation with composition can be checked directly on these
elements by gluing along the common boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BoundaryFunctor

open CategoryTheory

universe w u v i

variable {Component : Type u} [Groupoid.{v} Component] {F : Boundary.{w} Component ⥤ Type i}
  {hermitianData : Boundary.HermitianData Component} {T : Tensor F} {A B X : Boundary.{w} Component}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

namespace Reflection

/-- The boundary involution required in a reflection follows from the
Hermitian data. -/
def ofConj (hermitianData : Boundary.HermitianData Component) (c : F ⟶ Boundary.map hermitianData.bar ⋙ F)
    (h : ∀ (A : Boundary.{w} Component) (x : F.obj A),
      F.map (eqToHom (Boundary.map_involutive_obj hermitianData.bar hermitianData.bar_sq A))
        (c.app ((Boundary.map hermitianData.bar).obj A) (c.app A x)) = x) :
    Reflection F (Boundary.map hermitianData.bar) :=
  ⟨c, Boundary.map_involutive hermitianData.bar hermitianData.bar_sq, h⟩

variable (ρ : Reflection F (Boundary.map hermitianData.bar))

/-- Compatibility of conjugation with disjoint union. -/
def Monoidal (T : Tensor F) : Prop :=
  ∀ {A B} (x : F.obj A) (y : F.obj B),
    F.map (eqToHom (Boundary.map_sum hermitianData.bar A B)) (ρ.conj.app _ (T.pair x y)) =
      T.pair (ρ.conj.app A x) (ρ.conj.app B y)

/-- Conjugation in the coordinates of a morphism, with its incoming
boundary written as an outward dual. -/
def onArrow (hermitianLaws : hermitianData.HermitianLaws) (x : F.obj (B.sum (hermitianData.dual A))) :
    F.obj ((conjugateBoundary B).sum (hermitianData.dual (conjugateBoundary A))) :=
  F.map (barMap hermitianData hermitianLaws A B) (ρ.conj.app _ x)

theorem bar_outgoingClassEquiv (hermitianLaws : hermitianData.HermitianLaws)
    (x : F.obj (B.sum (hermitianData.dual A))) :
    bar hermitianData hermitianLaws ρ.regionConjugation (A := A) (B := B) (outgoingClassEquiv F _ x) =
      outgoingClassEquiv F _ (ρ.onArrow hermitianLaws x) := by
  rw [bar, ρ.conj_outgoingClassEquiv, outgoingClassEquiv_natural]
  rfl

end Reflection

namespace PairGluing

variable (S : PairGluing hermitianData T) (ρ : Reflection F (Boundary.map hermitianData.bar))

def Covariant (hermitianLaws : hermitianData.HermitianLaws) : Prop :=
  ∀ {A B X : Boundary.{w} Component} (g : F.obj (X.sum (hermitianData.dual B)))
    (f : F.obj (B.sum (hermitianData.dual A))),
    ρ.onArrow hermitianLaws (S.compose g f) = S.compose (ρ.onArrow hermitianLaws g) (ρ.onArrow hermitianLaws f)

/-- Construct the unitary bordism category from the sets F(A), their
pairing, contractions of boundary components and conjugation. -/
def unitary (commute : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime =
    hermitianData.reverseArrowOfTime ⋙ hermitianData.bar)
    (hermitian : hermitianData.ConjugatesRho commute) (monoidal : ρ.Monoidal T)
    (twist_invariant : ∀ {A} (x : F.obj A), F.map (Boundary.twist hermitianData.twistIso A) x = x)
    (covariant : S.Covariant ρ ((hermitianData.hermitianLaws_iff_conjugatesRho commute).mpr hermitian)) :
    UnitaryBordism (projection F) hermitianData where
  commute := commute
  hermitian := hermitian
  union := T.union
  gluing := S.toAction
  regionConjugation := ρ.regionConjugation
  monoidal := T.conjugationDisjointUnion ρ monoidal
  twist_invariant {A} x := by
    obtain ⟨x,rfl⟩ := (outgoingClassEquiv F A).surjective x
    rw [outgoingClassEquiv_natural, twist_invariant]
  covariant := by
    intro L A B X g f
    obtain ⟨g,rfl⟩ := (outgoingClassEquiv F (X.sum (hermitianData.dual B))).surjective g
    obtain ⟨f,rfl⟩ := (outgoingClassEquiv F (B.sum (hermitianData.dual A))).surjective f
    rw [S.compose_outgoingClassEquiv, ρ.bar_outgoingClassEquiv, ρ.bar_outgoingClassEquiv,
      ρ.bar_outgoingClassEquiv, S.compose_outgoingClassEquiv]
    exact congrArg (outgoingClassEquiv F _) (covariant g f)

end PairGluing

end Wormholes.Spatial.Germ.Outward.BoundaryFunctor
