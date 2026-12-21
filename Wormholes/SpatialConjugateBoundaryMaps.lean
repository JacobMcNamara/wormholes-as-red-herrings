module

public import Wormholes.SpatialGluingEquivalence
public import Wormholes.SpatialIncomingDisjointUnion
public import Wormholes.SpatialOutwardBar

/-!
# Conjugation of the incoming and outgoing boundary maps

The isomorphism identifying the underlying germs of A and A^∨
is compatible with conjugation. This lets us conjugate the two
boundary identifications separately.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}
  {forgetArrow : ForgetArrowOfTime hermitianData componentFunctor} {K : E ≌ E}
    {δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "γ" => ComponentMaps.conjugate K hermitianData.bar componentFunctor δ

theorem ComponentMaps.conjugate_pull (K : E ≌ E) (b₀ : Component ⥤ Component) (componentFunctor : Component ⥤ E)
    (δ₀ : b₀ ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor) (u : A ⟶ B)
      (x : ComponentMaps componentFunctor B M) :
    pull componentFunctor ((Boundary.map b₀).map u) (conjugate K b₀ componentFunctor δ₀ x) =
      conjugate K b₀ componentFunctor δ₀ (pull componentFunctor u x) := by
  funext i
  change componentFunctor.map (b₀.map (u.onPiece i).hom) ≫ δ₀.hom.app (B.piece (u.indexEquiv i)) ≫
    K.functor.map (x (u.indexEquiv i)) = δ₀.hom.app (A.piece i) ≫
      K.functor.map (componentFunctor.map (u.onPiece i).hom ≫ x (u.indexEquiv i))
  rw [K.functor.map_comp]
  exact δ₀.hom.naturality_assoc (u.onPiece i).hom _

def ForgetArrowOfTime.BarSquare (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)
    (hermitianLaws : hermitianData.HermitianLaws)
    (K : E ≌ E) (δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor) : Prop :=
  ∀ X : Component, componentFunctor.map (eqToHom (Functor.congr_obj hermitianLaws.comm X).symm) ≫
    forgetArrow.underlyingIso.hom.app (hermitianData.bar.obj X) ≫ δ.hom.app X =
      δ.hom.app (hermitianData.reverseArrowOfTime.obj X) ≫ K.functor.map (forgetArrow.underlyingIso.hom.app X)

theorem ForgetArrowOfTime.BarSquare.incoming (h : forgetArrow.BarSquare hermitianLaws K δ)
    (x : ComponentMaps componentFunctor A M) :
    pull componentFunctor (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A))
      (forgetArrow.incoming (γ x)) =
      γ (forgetArrow.incoming x) := by
  let U := (conjugateBoundary) (hermitianData.dual A)
  let V := hermitianData.dual ((conjugateBoundary) A)
  have hi : ∀ i : U.Index, U.piece i = V.piece i :=
    fun i => (Functor.congr_obj hermitianLaws.comm (A.piece i)).symm
  have he : (show U ⟶ V from Boundary.pointwise U.piece V.piece (fun i => eqToHom (hi i))) =
      eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A) := Boundary.pointwise_eqToHom U.piece
        V.piece hi
  erw [← he]
  funext i
  change componentFunctor.map (eqToHom (Functor.congr_obj hermitianLaws.comm (A.piece i)).symm) ≫
    forgetArrow.underlyingIso.hom.app (hermitianData.bar.obj (A.piece i)) ≫ δ.hom.app (A.piece i) ≫
      K.functor.map (x i) =
    δ.hom.app (hermitianData.reverseArrowOfTime.obj (A.piece i)) ≫
      K.functor.map (forgetArrow.underlyingIso.hom.app (A.piece i) ≫ x i)
  rw [K.functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc (componentFunctor.map _), h]

theorem ForgetArrowOfTime.BarSquare.join (h : forgetArrow.BarSquare hermitianLaws K δ)
    (x : ComponentMaps componentFunctor A M) (y : ComponentMaps componentFunctor B M) :
    pull componentFunctor (barMap hermitianData hermitianLaws A B) (join componentFunctor (γ y)
      (forgetArrow.incoming (γ x))) =
      γ (join componentFunctor y (forgetArrow.incoming x)) := by
  rw [barMap, pull_comp, pull_pair, pull_id, h.incoming]
  let U := (conjugateBoundary) (B.sum (hermitianData.dual A))
  let V := ((conjugateBoundary) B).sum ((conjugateBoundary) (hermitianData.dual A))
  have hi : ∀ i : U.Index, U.piece i = V.piece i := by
    rintro (i | i) <;> rfl
  have he : (show U ⟶ V from Boundary.pointwise U.piece V.piece (fun i => eqToHom (hi i))) =
      eqToHom (Boundary.map_sum hermitianData.bar B (hermitianData.dual A)) :=
        Boundary.pointwise_eqToHom U.piece V.piece hi
  erw [← he]
  funext i
  rcases i with i | i
  · change componentFunctor.map (𝟙 (hermitianData.bar.obj (B.piece i))) ≫ (γ y) i = (γ y) i
    erw [componentFunctor.map_id, Category.id_comp]
  · change componentFunctor.map (𝟙 (hermitianData.bar.obj (hermitianData.reverseArrowOfTime.obj
      (A.piece i)))) ≫ (γ (forgetArrow.incoming x)) i =
      (γ (forgetArrow.incoming x)) i
    erw [componentFunctor.map_id, Category.id_comp]

end Wormholes.Spatial.Germ.Outward
