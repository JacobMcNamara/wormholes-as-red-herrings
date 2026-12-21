module

public import Wormholes.SpatialKetDisjointUnion
public import Wormholes.SpatialOutwardSwap

/-!
# The empty manifold is a unit for disjoint union

The left unit isomorphism on outgoing boundaries gives the unit
law on bordisms. Symmetry gives the right unit law.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair unitL unitR swap map_sum map_empty appendEmpty
  split carry comp ident carry_comp carry_pair carry_unitL carry_unitR carry_ident)

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {A B : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component

private theorem unitL_pair {U : Boundary.{w} Component} (c : emptyBoundary ⟶ U) (f : A ⟶ B) :
    f ≫ unitL B ≫ paired c (𝟙 B) = unitL A ≫ paired c f := by
  apply Boundary.carry_injective
  ext x : 1
  change carry (comp (comp (pair c (ident B)) (unitL B)) f) x =
    carry (comp (pair c f) (unitL A)) x
  rw [carry_comp, carry_comp, carry_comp, carry_unitL, carry_unitL, carry_pair, carry_pair,
    Sum.map_inr, Sum.map_inr, carry_ident]

theorem unitL_swap (A : Boundary.{w} Component) :
    (show A ⟶ (emptyBoundary).sum A from unitL A) ≫ swap emptyBoundary A = unitR A := by
  apply Boundary.carry_injective
  ext x : 1
  change carry (comp (swap emptyBoundary A) (unitL A)) x = carry (unitR A) x
  rw [carry_comp, carry_unitL, Boundary.carry_swap, carry_unitR]
  rfl

private theorem transport_target {U U' : Boundary.{w} Component} (h : U = U')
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

private theorem map_unitL (F : Component ⥤ Component) (A : Boundary.{w} Component) :
    (Boundary.map F).map (unitL A) ≫ eqToHom (map_sum F emptyBoundary A) ≫
      eqToHom (congrArg (fun U => Boundary.sum U ((Boundary.map F).obj A)) (map_empty F)) =
      unitL ((Boundary.map F).obj A) := by
  rw [eqToHom_trans]
  exact transport_target _ _ _ HEq.rfl fun i => heq_of_eq (F.mapIso_refl (A.piece i))

private theorem keep (U : Boundary.{w} Component) (k : U.Index) (P : Component) (f : P ≅ U.piece k) :
    (⟨k, P, f ≪≫ ((((Iso.refl _ ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _) ≪≫ Iso.refl _)⟩ :
      U.ComponentIso) = ⟨k, P, f⟩ := by simp

private theorem unitL_middle (A B : Boundary.{w} Component) {U : Boundary.{w} Component}
    (h : U = emptyBoundary) (p : emptyBoundary ⟶ (emptyBoundary).sum U) :
    unitL (B.sum A) ≫ paired p (𝟙 (B.sum A)) ≫ swapMiddle emptyBoundary U B A =
      paired (unitL B) (unitL A ≫ eqToHom (congrArg (fun V => Boundary.sum V A) h.symm)) := by
  subst U
  rw [eqToHom_refl, Category.comp_id]
  apply Boundary.carry_injective
  ext x : 1
  obtain ⟨x,rfl⟩ := (split B A).symm.surjective x
  change carry (comp (comp (swapMiddle emptyBoundary emptyBoundary B A) (pair p (ident (B.sum A))))
    (unitL _)) _ =
    carry (pair (unitL B) (unitL A)) _
  rw [carry_comp, carry_comp, carry_unitL, carry_pair, Sum.map_inr, carry_ident, carry_pair]
  rcases x with ⟨k,P,f⟩ | ⟨k,P,f⟩
  · rw [Sum.map_inl, carry_unitL]
    exact keep (((emptyBoundary).sum B).sum ((emptyBoundary).sum A)) (.inl (.inr k)) P f
  · rw [Sum.map_inr, carry_unitL]
    exact keep (((emptyBoundary).sum B).sum ((emptyBoundary).sum A)) (.inr (.inr k)) P f

variable (hermitianData : Boundary.HermitianData Component)

theorem unitL_shuffle (A B : Boundary.{w} Component) :
    unitL (B.sum (hermitianData.dual A)) ≫
      paired (appendEmpty (dual_empty hermitianData) emptyBoundary) (𝟙 (B.sum (hermitianData.dual A))) ≫
        shuffle hermitianData emptyBoundary emptyBoundary A B =
        paired (unitL B) (hermitianData.inverseDualIso (unitL A)) := by
  rw [shuffle, ← Category.assoc (paired _ _), ← Category.assoc]
  rw [unitL_middle (hermitianData.dual A) B (dual_empty hermitianData), Boundary.pair_comp, Category.comp_id]
  have h := map_unitL hermitianData.reverseArrowOfTime A
  change hermitianData.inverseDualIso (unitL A) ≫ eqToHom (map_sum hermitianData.reverseArrowOfTime
    emptyBoundary A) ≫
      eqToHom (congrArg (fun U => Boundary.sum U (hermitianData.dual A)) (dual_empty hermitianData)) =
        unitL (hermitianData.dual A) at h
  erw [← h, Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (eqToHom _)
    (eqToHom _) (eqToHom _), eqToHom_trans]
  erw [eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.comp_id]

namespace Union

variable (unionData : Union boundaryFunctor) (hermitianData : Boundary.HermitianData Component)

/-- Disjoint union with ∅ on the left, using ∅ ⊔ A ≅ A. -/
def UnitLeft (z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) : Prop :=
  ∀ {A : Boundary.{w} Component} (x : OutgoingIsoClass boundaryFunctor A),
    relabelBoundary (unitL A) x = unionData.pair ((prepare hermitianData emptyBoundary).symm z) x

theorem unitLeft_iff (z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary)
    (Z : RegionIndex) (c : emptyBoundary ⟶ boundaryFunctor.obj Z)
    (hz : (prepare hermitianData emptyBoundary).symm z = present Z c) :
    unionData.UnitLeft hermitianData z ↔ ∀ P : RegionIndex, ∃ f : P ⟶ unionData.join Z P,
      boundaryFunctor.map f = unitL (boundaryFunctor.obj P) ≫ paired c (𝟙 (boundaryFunctor.obj P)) ≫
        unionData.compare Z P := by
  constructor
  · intro h P
    have ht := h (present (R := boundaryFunctor) P (𝟙 (boundaryFunctor.obj P)))
    rw [hz, pair_present, relabelBoundary_present, present_eq] at ht
    obtain ⟨f,hf⟩ := ht
    refine ⟨f, ?_⟩
    rw [Category.comp_id] at hf
    rw [← hf, IsIso.hom_inv_id_assoc]
  · intro h A x
    obtain ⟨P,g,rfl⟩ := presentation x
    obtain ⟨f,hf⟩ := h P
    rw [hz, pair_present, relabelBoundary_present, present_eq]
    refine ⟨f, ?_⟩
    apply (cancel_epi (show A ⟶ (emptyBoundary).sum A from unitL A)).mp
    rw [← Category.assoc, IsIso.hom_inv_id_assoc, hf, ← Category.assoc _ _ (unionData.compare Z P),
      ← Category.assoc g, unitL_pair, Category.assoc]

theorem tensor_left {z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary}
    (h : unionData.UnitLeft hermitianData z) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    change hermitianData (unitL A) (unitL B) x = unionData.tensor hermitianData z x := by
  let y := (prepare hermitianData emptyBoundary).symm z
  have he := unionData.pair_relabelBoundary (appendEmpty (dual_empty hermitianData) emptyBoundary)
    (𝟙 (B.sum (hermitianData.dual A))) y x
  have hy : relabelBoundary (appendEmpty (dual_empty hermitianData) emptyBoundary) y = z :=
    (prepare hermitianData emptyBoundary).apply_symm_apply z
  rw [hy, relabelBoundary_id] at he
  rw [tensor, he, ← h x, relabelBoundary_comp, relabelBoundary_comp, change, unitL_shuffle]

theorem tensor_right {z : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary}
    (h : unionData.UnitLeft hermitianData z) (s : unionData.Symmetric)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    change hermitianData (unitR A) (unitR B) x = unionData.tensor hermitianData x z := by
  rw [← unionData.tensor_swap hermitianData s z x, ← unionData.tensor_left hermitianData h x, change_comp,
    unitL_swap, unitL_swap]

end Union

end Wormholes.Spatial.Germ.Outward
