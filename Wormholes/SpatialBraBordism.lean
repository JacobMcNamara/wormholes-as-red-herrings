module

public import Wormholes.SpatialOutwardDagger
public import Wormholes.SpatialKetBoundary

/-!
# The bra bordism in (3.33)

Taking the adjoint of |N⟩_Bord gives a bordism B ⊔ Ā ⟶ ∅.
Here we express its boundary identifications in terms of those
of N†, keeping the order of the two incoming components explicit.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair ident unitL unitR swap split carry comp carry_comp carry_pair
  carry_unitR carry_unitL carry_swap appendEmpty map_sum pair_comp swap_trans swap_square)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "emptyBoundary" => Boundary.empty Component
local notation "δ" => hermitianData.onFamily.dualRho

private theorem bra_transport {U U' : Boundary.{w} Component} (h : U = U')
    (f : Boundary.ComponentwiseIso A U) (g : Boundary.ComponentwiseIso A U') (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i, HEq (f.onPiece i) (g.onPiece i)) :
    (show A ⟶ U from f) ≫ eqToHom h = g := by
  subst U'
  rw [eqToHom_refl, Category.comp_id]
  obtain ⟨e,k⟩ := f
  obtain ⟨e',k'⟩ := g
  have h' : e = e' := eq_of_heq he
  subst e'
  exact Boundary.ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i)

private theorem map_appendEmpty (J : Component ⥤ Component) (h : U = emptyBoundary)
    (A : Boundary.{w} Component) :
    (Boundary.map J).map (appendEmpty h A) ≫ eqToHom (map_sum J A U) =
      appendEmpty ((congrArg (Boundary.map J).obj h).trans (Boundary.map_empty J))
        ((Boundary.map J).obj A) := by
  subst U
  let T := (Boundary.map J).obj A
  let e := congrArg (Boundary.sum T) (Boundary.map_empty J)
  apply (cancel_mono (eqToHom e)).mp
  rw [Category.assoc, eqToHom_trans]
  have he {W : Boundary.{w} Component} (k : W = emptyBoundary) :
      appendEmpty k T ≫ eqToHom (congrArg (Boundary.sum T) k) = unitR T := by
    subst W
    rw [eqToHom_refl, Category.comp_id]
    rfl
  erw [he (Boundary.map_empty J)]
  exact bra_transport _ _ _ HEq.rfl fun i => heq_of_eq (J.mapIso_refl (A.piece i))

private theorem bra_empty (h : U = emptyBoundary) (q : U ⟶ emptyBoundary) (v : A ⟶ B) :
    appendEmpty h A ≫ swap A U ≫ paired q v = v ≫ unitL B := by
  subst U
  apply Boundary.carry_injective
  ext x : 1
  change carry (comp (comp (pair q v) (swap A emptyBoundary)) (unitR A)) x =
    carry (comp (unitL B) v) x
  rw [carry_comp, carry_comp, carry_comp, carry_unitR, carry_swap, carry_unitL]
  change carry (pair q v) ((split emptyBoundary A).symm (Sum.inr x)) = _
  rw [carry_pair, Sum.map_inr]

private theorem bra_sum {P Q : Boundary.{w} Component} (e : P = A.sum B) (k : Q = X.sum Y)
    (f : P ⟶ Q) (g : Q ⟶ P) (a : A ⟶ X) (c : B ⟶ Y) (x : X ⟶ A) (y : Y ⟶ B)
    (hf : f ≫ eqToHom k = eqToHom e ≫ paired a c)
    (hg : f ≫ g = 𝟙 P) (ha : a ≫ x = 𝟙 A) (hb : c ≫ y = 𝟙 B) :
    g = eqToHom k ≫ paired x y ≫ eqToHom e.symm := by
  apply (cancel_epi f).mp
  rw [hg, ← Category.assoc, hf, Category.assoc, ← Category.assoc (paired _ _),
    pair_comp, ha, hb, Boundary.pair_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem dualRho_sum (A B : Boundary.{w} Component) :
    δ (A.sum B) = eqToHom (map_sum hermitianData.bar A B) ≫ paired (δ A) (δ B) ≫
      eqToHom (map_sum hermitianData.reverseArrowOfTime A B).symm := by
  exact bra_sum (map_sum hermitianData.reverseArrowOfTime A B) (map_sum hermitianData.bar A B)
    (invDualRho hermitianData (A.sum B)) (δ (A.sum B))
    (invDualRho hermitianData A) (invDualRho hermitianData B) (δ A) (δ B)
      (invDualRho_map_sum hermitianData A B) (invDualRho_dualRho hermitianData (A.sum B))
    (invDualRho_dualRho hermitianData A) (invDualRho_dualRho hermitianData B)

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

local notation "σ" => hermitianData.onFamily.invRho (hermitianData.family_laws hermitianLaws)

def braBoundaryMap (A B : Boundary.{w} Component) :
    A.sum (hermitianData.dual B) ⟶ (emptyBoundary).sum (hermitianData.dual (B.sum (conjugateBoundary A))) :=
  paired (Groupoid.inv (σ A) ≫ (conjugationFunctor).map (invDualRho hermitianData A) ≫ δ (conjugateBoundary A))
    (𝟙 (hermitianData.dual B)) ≫
    swap _ _ ≫ eqToHom (map_sum hermitianData.reverseArrowOfTime B (conjugateBoundary A)).symm ≫ unitL _

private theorem daggerMap_empty (B : Boundary.{w} Component) :
    (conjugationFunctor).map (appendEmpty (dual_empty hermitianData) B) ≫ daggerMap hermitianData hermitianLaws
      emptyBoundary B =
      δ B ≫ unitL (hermitianData.dual B) := by
  rw [daggerMap, ← Category.assoc, map_appendEmpty]
  exact bra_empty _ _ _

private theorem bra_swap (u : A ⟶ X) (v : B ⟶ Y) (k : A ⟶ V) :
    (swap B A : _ ⟶ _) ≫ paired u v ≫ paired (Groupoid.inv u ≫ k) (𝟙 Y) ≫ swap V Y =
      paired v k := by
  rw [← Category.assoc (paired u v), pair_comp, Category.comp_id, ← Category.assoc u,
    Groupoid.comp_inv, Category.id_comp, swap_trans, ← Category.assoc, swap_square,
    Category.id_comp]

private theorem bra_finish {P Q W : Boundary.{w} Component} (c : P ⟶ B.sum A)
    (u : A ⟶ X) (v : B ⟶ Y) (k : A ⟶ V) (s : Y.sum V ⟶ Q) (t : Q ⟶ W) :
    (c ≫ paired v k ≫ s) ≫ t = (c ≫ swap B A ≫ paired u v) ≫
      paired (Groupoid.inv u ≫ k) (𝟙 Y) ≫ swap V Y ≫ s ≫ t := by
  rw [← bra_swap u v k]
  simp only [Category.assoc]

private theorem bra_left_aux {P Q W : Boundary.{w} Component} (f : P ⟶ Q) (k : A ⟶ U)
    (r : Q ⟶ B.sum U) (s : P ⟶ B.sum A) (v : B ⟶ Y) (w : U ⟶ V) (t : Y.sum V ⟶ W)
    (h : f ≫ r = s ≫ paired (𝟙 B) k) :
    f ≫ r ≫ paired v w ≫ t = s ≫ paired v (k ≫ w) ≫ t := by
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc (paired _ _),
    pair_comp, Category.id_comp]

private theorem bra_left (A B : Boundary.{w} Component) :
    (conjugationFunctor).map (paired (𝟙 B) (invDualRho hermitianData A)) ≫ δ (B.sum (conjugateBoundary A)) =
      eqToHom (map_sum hermitianData.bar B (hermitianData.dual A)) ≫
        paired (δ B) ((conjugationFunctor).map (invDualRho hermitianData A) ≫ δ (conjugateBoundary A)) ≫
          eqToHom (map_sum hermitianData.reverseArrowOfTime B (conjugateBoundary A)).symm := by
  have h : (conjugationFunctor).map (paired (𝟙 B) (invDualRho hermitianData A)) ≫
    eqToHom (map_sum hermitianData.bar B (conjugateBoundary A)) =
      eqToHom (map_sum hermitianData.bar B (hermitianData.dual A)) ≫
        paired ((conjugationFunctor).map (𝟙 B)) ((conjugationFunctor).map (invDualRho hermitianData A)) :=
    Boundary.map_pair hermitianData.bar (𝟙 B) (invDualRho hermitianData A)
  rw [(conjugationFunctor).map_id] at h
  rw [dualRho_sum]
  exact bra_left_aux _ _ _ _ _ _ _ h

theorem bra_boundary (A B : Boundary.{w} Component) :
    (conjugationFunctor).map (paired (𝟙 B) (invDualRho hermitianData A) ≫
      appendEmpty (dual_empty hermitianData) _) ≫
      daggerMap hermitianData hermitianLaws emptyBoundary (B.sum (conjugateBoundary A)) =
        daggerMap hermitianData hermitianLaws A B ≫ braBoundaryMap hermitianData hermitianLaws A B := by
  rw [Functor.map_comp, Category.assoc, daggerMap_empty]
  erw [← Category.assoc ((conjugationFunctor).map (paired (𝟙 B) (invDualRho hermitianData A))), bra_left]
  exact bra_finish (eqToHom (map_sum hermitianData.bar B (hermitianData.dual A))) (σ A) (δ B)
    ((conjugationFunctor).map (invDualRho hermitianData A) ≫ δ (conjugateBoundary A))
      (eqToHom (map_sum hermitianData.reverseArrowOfTime B (conjugateBoundary A)).symm) (unitL _)

theorem dagger_ketBordism (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dagger hermitianData hermitianLaws regionConjugation (ketBordism hermitianData A B x) =
      relabelBoundary (braBoundaryMap hermitianData hermitianLaws A B) (dagger hermitianData hermitianLaws
      regionConjugation x) := by
  rw [dagger_eq, ketBordism, regionConjugation.conj_relabelBoundary, dagger_eq, relabelBoundary_comp,
    relabelBoundary_comp, bra_boundary]

end Wormholes.Spatial.Germ.Outward
