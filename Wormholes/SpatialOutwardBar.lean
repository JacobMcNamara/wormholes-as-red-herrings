module

public import Wormholes.GermOutwardConjugation
public import Wormholes.SpatialOutwardFunctor
public import Wormholes.SpatialOutwardEnds
public import Wormholes.SpatialHermitianConjugate

/-!
# Conjugation of a bordism N : A ⟶ B

Write the whole boundary as B ⊔ A^∨. On the outgoing boundary
we conjugate B. For the incoming boundary use the identification
of the conjugate of A^∨ with Ā^∨.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_comp map_sum pair_eqToHom)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
    (hermitianLaws : hermitianData.HermitianLaws)
  {A B U V : Boundary.{w} Component}

local notation "conjugationFunctor" => Boundary.map hermitianData.bar

def barMap (A B : Boundary.{w} Component) :
    (conjugationFunctor).obj (B.sum (hermitianData.dual A)) ⟶ ((conjugationFunctor).obj B).sum
      (hermitianData.dual ((conjugationFunctor).obj A)) :=
  eqToHom (map_sum hermitianData.bar B (hermitianData.dual A)) ≫
    paired (𝟙 _) (eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A))

theorem barMap_transport (A B : Boundary.{w} Component) :
    barMap hermitianData hermitianLaws A B = eqToHom ((map_sum hermitianData.bar B (hermitianData.dual A)).trans
      (congrArg (Boundary.sum ((conjugationFunctor).obj B)) (hermitianData.commute_at rfl hermitianLaws.comm
        A))) := by
  rw [barMap, paired, show 𝟙 ((conjugationFunctor).obj B) = eqToHom (rfl : (conjugationFunctor).obj B =
    _) from rfl,
    pair_eqToHom, eqToHom_trans]

theorem bar_dual_natural (u : A ⟶ U) :
    (conjugationFunctor).map (hermitianData.inverseDualIso u) ≫ eqToHom (hermitianData.commute_at rfl
      hermitianLaws.comm U) =
      eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A) ≫ hermitianData.inverseDualIso
        ((conjugationFunctor).map u) := by
  have h : hermitianData.inverseDualIso ((conjugationFunctor).map u) =
      eqToHom (hermitianData.commute_at rfl hermitianLaws.comm A).symm ≫
        (conjugationFunctor).map (hermitianData.inverseDualIso u) ≫
        eqToHom (hermitianData.commute_at rfl hermitianLaws.comm U) :=
    Functor.congr_hom (Boundary.map_commute hermitianData.bar hermitianData.reverseArrowOfTime
      hermitianLaws.comm) u
  rw [h, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem barMap_natural (u : A ⟶ U) (v : B ⟶ V) :
    (conjugationFunctor).map (paired v (hermitianData.inverseDualIso u)) ≫ barMap hermitianData hermitianLaws
      U V =
      barMap hermitianData hermitianLaws A B ≫ paired ((conjugationFunctor).map v)
        (hermitianData.inverseDualIso ((conjugationFunctor).map u)) := by
  have hp : (conjugationFunctor).map (paired v (hermitianData.inverseDualIso u)) ≫
    eqToHom (map_sum hermitianData.bar V (hermitianData.dual U)) =
      eqToHom (map_sum hermitianData.bar B (hermitianData.dual A)) ≫ paired ((conjugationFunctor).map v)
        ((conjugationFunctor).map (hermitianData.inverseDualIso u)) :=
    Boundary.map_pair hermitianData.bar v (hermitianData.inverseDualIso u)
  rw [barMap, barMap, ← Category.assoc, hp, Category.assoc, Category.assoc,
    pair_comp, pair_comp, Category.comp_id, Category.id_comp, bar_dual_natural hermitianData hermitianLaws]

variable (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))

def bar (x : BordismIsoClass boundaryFunctor hermitianData A B) : BordismIsoClass boundaryFunctor hermitianData
    ((conjugationFunctor).obj A) ((conjugationFunctor).obj B) :=
  relabelBoundary (barMap hermitianData hermitianLaws A B) (regionConjugation.conj x)

theorem bar_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (change hermitianData u v x) = change hermitianData
      ((conjugationFunctor).map u) ((conjugationFunctor).map v)
      (bar hermitianData hermitianLaws regionConjugation x) := by
  rw [bar, bar, change, change, regionConjugation.conj_relabelBoundary, relabelBoundary_comp,
    relabelBoundary_comp, barMap_natural]

theorem bar_bar (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws regionConjugation x) =
      change hermitianData (eqToHom (hermitianData.bar_sq_at rfl A)) (eqToHom (hermitianData.bar_sq_at rfl
        B)) x := by
  rw [bar, bar, regionConjugation.conj_relabelBoundary, regionConjugation.conj_conj, relabelBoundary_comp,
    relabelBoundary_comp,
    barMap_transport, barMap_transport, eqToHom_map, eqToHom_trans, eqToHom_trans,
    change, Boundary.HermitianData.inverseDualIso, eqToHom_map]
  erw [paired, pair_eqToHom]

theorem bar_bar_heq (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    HEq (bar hermitianData hermitianLaws regionConjugation (bar hermitianData hermitianLaws regionConjugation
    x)) x := by
  rw [bar_bar]
  exact change_heq hermitianData _ _ x

end Wormholes.Spatial.Germ.Outward
