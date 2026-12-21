module

public import Wormholes.SpatialOutwardEnds
public import Wormholes.SpatialOutwardFunctor
public import Wormholes.SpatialHermitianFamily
public import Wormholes.SpatialHermitianDagger

/-!
# The boundary identification for N†

After conjugation, interchange the two parts of the boundary
and use the Hermitian structures of A and B as in (3.17).
Applying this operation twice restores the given identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Wormholes.Spatial.Boundary (paired swap map_sum map_pair map_swap map_involutive_obj
  pair_comp swap_square swap_trans map_sum_double)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

private theorem swap_cancel {A D E U : Boundary.{w} Component} (u : D ⟶ E) (v : A ⟶ U) :
    (show A.sum D ⟶ D.sum A from swap A D) ≫ paired u v ≫ swap E U = paired v u := by
  rw [swap_trans, ← Category.assoc, swap_square, Category.id_comp]

private theorem map_pair_swap (F : Component ⥤ Component) {A D E U : Boundary.{w} Component} (u : D ⟶ E)
    (v : A ⟶ U) :
    (Boundary.map F).map (swap A D) ≫ (Boundary.map F).map (paired u v) ≫
        eqToHom (map_sum F E U) ≫ swap ((Boundary.map F).obj E) ((Boundary.map F).obj U) =
      eqToHom (map_sum F A D) ≫ paired ((Boundary.map F).map v) ((Boundary.map F).map u) := by
  have hp : (Boundary.map F).map (paired u v) ≫ eqToHom (map_sum F E U) =
      eqToHom (map_sum F D A) ≫ paired ((Boundary.map F).map u) ((Boundary.map F).map v) :=
    map_pair F u v
  rw [← Category.assoc ((Boundary.map F).map (paired u v)), hp, Category.assoc,
    ← Category.assoc, map_swap, Category.assoc]
  exact congrArg (fun k => eqToHom (map_sum F A D) ≫ k)
    (swap_cancel ((Boundary.map F).map u) ((Boundary.map F).map v))

variable (hermitianData : Boundary.HermitianData Component) (hermitianLaws : hermitianData.HermitianLaws)

local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "inverseRho" => hermitianData.onFamily.invRho (hermitianData.family_laws hermitianLaws)
local notation "dualRho" => hermitianData.onFamily.dualRho

/-- The comparison uses the outward order of the two boundary blocks. -/
def daggerMap (A B : Boundary.{w} Component) :
    (conjugationFunctor).obj (B.sum (hermitianData.dual A)) ⟶ A.sum (hermitianData.dual B) :=
  eqToHom (map_sum hermitianData.bar B (hermitianData.dual A)) ≫ swap _ _ ≫ paired (inverseRho A) (dualRho B)

theorem daggerMap_square (A B : Boundary.{w} Component) :
    (conjugationFunctor).map (daggerMap hermitianData hermitianLaws A B) ≫
      daggerMap hermitianData hermitianLaws B A =
      eqToHom (map_involutive_obj hermitianData.bar hermitianData.bar_sq (B.sum (hermitianData.dual A))) := by
  have hu : (conjugationFunctor).map (inverseRho A) ≫ dualRho A = eqToHom (map_involutive_obj hermitianData.bar
    hermitianData.bar_sq (hermitianData.dual A)) :=
    hermitianData.onFamily.invRho_cancel (hermitianData.family_laws hermitianLaws) A
  have hv : (conjugationFunctor).map (dualRho B) ≫ inverseRho B = eqToHom (map_involutive_obj hermitianData.bar
    hermitianData.bar_sq B) :=
    hermitianData.onFamily.dualRho_cancel (hermitianData.family_laws hermitianLaws) B
  have h := map_pair_swap hermitianData.bar (inverseRho A) (dualRho B)
  unfold daggerMap
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  simp only [← Category.assoc] at h
  simp only [← Category.assoc]
  rw [Category.assoc ((conjugationFunctor).map (eqToHom _)), Category.assoc ((conjugationFunctor).map
    (eqToHom _)),
    Category.assoc ((conjugationFunctor).map (eqToHom _))]
  erw [h, Category.assoc, Category.assoc, pair_comp, hv, hu]
  exact map_sum_double hermitianData.bar hermitianData.bar_sq B (hermitianData.dual A)

end Wormholes.Spatial.Germ.Outward
