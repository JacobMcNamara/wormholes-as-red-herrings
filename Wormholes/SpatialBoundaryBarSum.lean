module

public import Wormholes.SpatialBoundaryMap
public import Wormholes.SpatialComponentIdentifications

/-!
# Associativity of the conjugate sum on finite families

Transport the functorial action and the comparison for a disjoint
union along the two specified equalities of object functions. After
these transports the two orders of reassociation induce the same
permutation and the same isomorphism on each component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (F : Component ⥤ Component)
  {barObj : Boundary.{w} Component → Boundary.{w} Component} (e : barObj = (map F).obj)
  {s : Boundary.{w} Component → Boundary.{w} Component → Boundary.{w} Component} (hs : s = sum)

def barChange {A B : Boundary.{w} Component} (f : A ⟶ B) : barObj A ⟶ barObj B :=
  eqToHom (congrFun e A) ≫ (map F).map f ≫ eqToHom (congrFun e B).symm

include e hs in
theorem barSum_eq (A B : Boundary.{w} Component) : s (barObj A) (barObj B) = barObj (s A B) := by
  subst s barObj
  exact (map_sum F A B).symm

def barSum (A B : Boundary.{w} Component) : s (barObj A) (barObj B) ⟶ barObj (s A B) :=
  eqToHom (barSum_eq F e hs A B)

private theorem pair_transport_eq {A B D E : Boundary.{w} Component}
    (ha : A = B) (hd : D = E) :
    pair (eqToHom ha) (eqToHom hd) = eqToHom (congrArg₂ sum ha hd) := by
  subst B E
  apply carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A D).symm.surjective z
  change carry (pair (ident A) (ident D)) _ = carry (ident _) _
  rw [carry_pair, carry_ident]
  cases z <;> simp only [Sum.map_inl, Sum.map_inr, carry_ident]

private theorem relabel_transport {A B A' B' : Boundary.{w} Component} (hA : A = A') (hB : B = B')
    (f : ComponentwiseIso A B) (g : ComponentwiseIso A' B') (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i j, HEq i j → HEq (f.onPiece i) (g.onPiece j)) :
    eqToHom hA ≫ g = f ≫ eqToHom hB := by
  subst A' B'
  have hfg : f = g := by
    obtain ⟨e, k⟩ := f
    obtain ⟨e', l⟩ := g
    have h : e = e' := eq_of_heq he
    subst e'
    exact ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i i (HEq.refl i))
  rw [hfg]
  simp

local notation "mapBoundary" => Functor.obj (map F)

private theorem map_reassoc (A B D : Boundary.{w} Component)
    (h₁ : (mapBoundary A).sum ((mapBoundary B).sum (mapBoundary D)) = mapBoundary (A.sum (B.sum D)))
    (h₂ : ((mapBoundary A).sum (mapBoundary B)).sum (mapBoundary D) = mapBoundary ((A.sum B).sum D)) :
    eqToHom h₁ ≫ (map F).map (reassoc A B D) =
      reassoc (mapBoundary A) (mapBoundary B) (mapBoundary D) ≫ eqToHom h₂ := by
  refine relabel_transport h₁ h₂ _ _ HEq.rfl ?_
  intro i j hij
  have he : i = j := eq_of_heq hij
  subst j
  rcases i with i | (i | i)
  · exact heq_of_eq (F.mapIso_refl (A.piece i)).symm
  · exact heq_of_eq (F.mapIso_refl (B.piece i)).symm
  · exact heq_of_eq (F.mapIso_refl (D.piece i)).symm

theorem barSum_assoc (A B D : Boundary.{w} Component) :
    comp (barChange F e (reassocAt hs A B D))
      (comp (barSum F e hs A (s B D)) (pairAt hs (ident (barObj A)) (barSum F e hs B D))) =
    comp (barSum F e hs (s A B) D)
      (comp (pairAt hs (barSum F e hs A B) (ident (barObj D)))
        (reassocAt hs (barObj A) (barObj B) (barObj D))) := by
  subst s barObj
  have h₁ := pair_transport_eq (rfl : mapBoundary A = mapBoundary A) (barSum_eq F rfl rfl B D)
  have h₂ := pair_transport_eq (barSum_eq F rfl rfl A B) (rfl : mapBoundary D = mapBoundary D)
  change ((show (mapBoundary A).sum ((mapBoundary B).sum (mapBoundary D)) ⟶ (mapBoundary A).sum (mapBoundary (B.sum D)) from
    pair (eqToHom (rfl : mapBoundary A = mapBoundary A)) (eqToHom (barSum_eq F rfl rfl B D))) ≫
      eqToHom (barSum_eq F rfl rfl A (B.sum D))) ≫ barChange F rfl (reassoc A B D) =
    ((show (mapBoundary A).sum ((mapBoundary B).sum (mapBoundary D)) ⟶ ((mapBoundary A).sum (mapBoundary B)).sum (mapBoundary D) from
      reassoc (mapBoundary A) (mapBoundary B) (mapBoundary D)) ≫
        pair (eqToHom (barSum_eq F rfl rfl A B)) (eqToHom (rfl : mapBoundary D = mapBoundary D))) ≫
          eqToHom (barSum_eq F rfl rfl (A.sum B) D)
  rw [h₁, h₂, eqToHom_trans, Category.assoc, eqToHom_trans]
  simp only [barChange, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact map_reassoc F A B D _ _

end Wormholes.Spatial.Boundary
