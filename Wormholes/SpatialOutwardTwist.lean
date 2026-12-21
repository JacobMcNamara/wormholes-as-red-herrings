module

public import Wormholes.SpatialOutwardDagger
public import Wormholes.SpatialOutwardUnion

/-!
# Applying θ on every connected component of a boundary

For a representative with all components outgoing, the twist fixes
its isomorphism class precisely when it extends over the region.
The corresponding statement for A ⟶ B uses B ⊔ A^∨ as in (3.10).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "ρ" => hermitianData.rhoAt rfl
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

/-- An automorphism extending the twist exists for each object of
the groupoid D. The existential quantifier is inside the universal one. -/
def TwistExtends (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component) : Prop :=
  ∀ X : RegionIndex, ∃ f : X ⟶ X, boundaryFunctor.map f = Boundary.twist hermitianData.twistIso
    (boundaryFunctor.obj X)

theorem relabelBoundary_twist_iff :
    (∀ {A : Boundary.{w} Component} (x : OutgoingIsoClass boundaryFunctor A), relabelBoundary
      (Boundary.twist hermitianData.twistIso A) x = x) ↔
      TwistExtends boundaryFunctor hermitianData := by
  constructor
  · intro h X
    have hh := (relabelBoundary_fixed_iff (R := boundaryFunctor) X (𝟙 _) (Boundary.twist hermitianData.twistIso
      (boundaryFunctor.obj X))).mp
      (h (present X (𝟙 _)))
    simpa using hh
  · intro h A x
    obtain ⟨X,c,rfl⟩ := presentation x
    apply (relabelBoundary_fixed_iff X c _).mpr
    obtain ⟨f,hf⟩ := h X
    refine ⟨f, ?_⟩
    have hn : c ≫ Boundary.twist hermitianData.twistIso (boundaryFunctor.obj X) =
      Boundary.twist hermitianData.twistIso A ≫ c :=
      Boundary.twist_natural hermitianData.twistIso c
    rw [hf, ← Category.assoc, hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem simultaneous (hermitianLaws : hermitianData.HermitianLaws)
    (h : TwistExtends boundaryFunctor hermitianData) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    change hermitianData (Boundary.twist hermitianData.twistIso A) (Boundary.twist hermitianData.twistIso
      B) x = x := by
  have hd : hermitianData.inverseDualIso (Boundary.twist hermitianData.twistIso A) =
    Boundary.twist hermitianData.twistIso (hermitianData.dual A) :=
    (hermitianData.family_laws hermitianLaws).reverseArrowOfTime_twist A
  rw [change, hd, paired, ← Boundary.twist_pair]
  exact (relabelBoundary_twist_iff hermitianData).mpr h x

theorem twist_move (hermitianLaws : hermitianData.HermitianLaws)
    (h : TwistExtends boundaryFunctor hermitianData) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso A) x = relabelOutgoing hermitianData
      (Boundary.twist hermitianData.twistIso B) x := by
  apply (relabelOutgoing hermitianData (Boundary.twist hermitianData.twistIso B)).injective
  have hi : Boundary.twist hermitianData.twistIso B ≫ Boundary.twist hermitianData.twistIso B = 𝟙 B :=
    (hermitianData.family_laws hermitianLaws).square B
  rw [outgoing_incoming, simultaneous hermitianData hermitianLaws h, outgoing_comp, hi, outgoing_id]

theorem conjugate_rho_inv (hermitianLaws : hermitianData.HermitianLaws) (A : Boundary.{w} Component) :
    (conjugationFunctor).map (Groupoid.inv (ρ A)) =
      eqToHom (hermitianData.commute_at rfl hermitianLaws.comm (conjugateBoundary A)) ≫
        Groupoid.inv (ρ (conjugateBoundary A)) ≫ Boundary.twist hermitianData.twistIso (conjugateBoundary
          A) := by
  apply (cancel_epi ((conjugationFunctor).map (ρ A))).mp
  rw [← (conjugationFunctor).map_comp, Groupoid.comp_inv, (conjugationFunctor).map_id]
  have hb : (conjugationFunctor).map (ρ A) ≫ eqToHom (hermitianData.commute_at rfl hermitianLaws.comm
    (conjugateBoundary A)) =
      Boundary.twist hermitianData.twistIso (conjugateBoundary A) ≫ ρ (conjugateBoundary A) := by
    rw [rho_family, rho_family]
    exact hermitianData.onFamily.barRho_eq (hermitianData.family_laws hermitianLaws) A
  rw [← Category.assoc, hb, Category.assoc, ← Category.assoc (ρ (conjugateBoundary A)), Groupoid.comp_inv,
    Category.id_comp]
  exact ((hermitianData.family_laws hermitianLaws).square (conjugateBoundary A)).symm

end Wormholes.Spatial.Germ.Outward
