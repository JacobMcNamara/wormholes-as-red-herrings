module

public import Wormholes.SpatialPartialDuality
public import Wormholes.SpatialHermitianFamily
public import Wormholes.SpatialHermitianDagger

/-!
# The ket bordism |N⟩_Bord, (3.31)

For N : A ⟶ B the paper precomposes with ρ_A⁻¹, then uses
partial duality. Equivalently, partially dualize A first and apply
(ρ_A^∨)⁻¹ : A^∨ ⟶ Ā to the second output. Both descriptions
give |N⟩_Bord : ∅ ⟶ B ⊔ Ā. See `ketBordism_eq`.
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

theorem reverseMap_twice (A B : Boundary.{w} Component) :
    reverseMap hermitianData A B ≫ reverseMap hermitianData (hermitianData.dual B) (hermitianData.dual A) =
      paired (hermitianData.eta B) (hermitianData.inverseDualIso (hermitianData.eta A)) := by
  unfold reverseMap
  erw [Category.assoc, ← Category.assoc (paired _ _), swap_trans,
    Category.assoc, pair_trans, Category.comp_id, Category.id_comp,
    ← Category.assoc, swap_square, Category.id_comp]
  unfold Boundary.HermitianData.inverseDualIso Boundary.HermitianData.eta
  erw [eqToHom_map]
  rfl

theorem reverse_twice (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    reverse hermitianData (hermitianData.dual B) (hermitianData.dual A) (reverse hermitianData A B x) =
      change hermitianData (hermitianData.eta A) (hermitianData.eta B) x := by
  rw [reverse, reverse, relabelBoundary_comp, reverseMap_twice, change]

theorem reverse_involutive (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    HEq (reverse hermitianData (hermitianData.dual B) (hermitianData.dual A)
      (reverse hermitianData A B x)) x := by
  rw [reverse_twice]
  exact change_heq hermitianData (hermitianData.dual_sq A).symm (hermitianData.dual_sq B).symm x

/-- (ρ_A^∨)⁻¹ : A^∨ ⟶ Ā. The equality (Ā^∨)^∨ = Ā
is explicit in this expression. -/
def invDualRho (A : Boundary.{w} Component) : hermitianData.dual A ⟶ conjugateBoundary A :=
  hermitianData.inverseDualIso (ρ A) ≫ eqToHom (hermitianData.dual_sq (conjugateBoundary A))

theorem rho_family (A : Boundary.{w} Component) : ρ A = hermitianData.onFamily.rho.hom.app A :=
  Category.comp_id _

theorem invDualRho_dualRho (A : Boundary.{w} Component) :
    invDualRho hermitianData A ≫ hermitianData.onFamily.dualRho A = 𝟙 (hermitianData.dual A) := by
  erw [invDualRho, rho_family, Category.assoc]
  change hermitianData.inverseDualIso (hermitianData.onFamily.rho.hom.app A) ≫ eqToHom (hermitianData.dual_sq
    (conjugateBoundary A)) ≫
    eqToHom (hermitianData.dual_sq (conjugateBoundary A)).symm ≫ Groupoid.inv (hermitianData.inverseDualIso
      (hermitianData.onFamily.rho.hom.app A)) = _
  erw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    Groupoid.comp_inv]
  rfl

def ketBordism (A B : Boundary.{w} Component) :
    BordismIsoClass boundaryFunctor hermitianData A B ≃ BordismIsoClass boundaryFunctor hermitianData
      (Boundary.empty Component) (B.sum (conjugateBoundary A)) :=
  relabelBoundary (paired (𝟙 B) (invDualRho hermitianData A) ≫ appendEmpty (dual_empty hermitianData) _)

theorem ketBordism_eq (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    ketBordism hermitianData A B x =
      relabelOutgoing hermitianData (paired (𝟙 B) (eqToHom (hermitianData.dual_sq (conjugateBoundary A))))
        (dualizeInput hermitianData (hermitianData.dual (conjugateBoundary A)) B (relabelIncoming hermitianData
          (ρ A) x)) := by
  rw [dualizeInput_incoming, outgoing_comp]
  erw [pair_comp, Category.comp_id]
  exact (relabelBoundary_comp _ _ x).symm.trans (dualizeInput_relabelBoundary hermitianData (paired (𝟙 B)
    (invDualRho hermitianData A)) x)

theorem invDualRho_natural (u : A ⟶ U) :
    hermitianData.inverseDualIso u ≫ invDualRho hermitianData U = invDualRho hermitianData A ≫
      (conjugationFunctor).map u := by
  have hr : u ≫ ρ U = ρ A ≫ hermitianData.inverseDualIso ((conjugationFunctor).map u) := by
    rw [rho_family, rho_family]
    exact Boundary.rhoFamily_natural hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho u
  rw [invDualRho, invDualRho, ← Category.assoc, ← dual_comp, hr, dual_comp, dual_twice]
  unfold Boundary.HermitianData.eta
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.assoc]

theorem ketBordism_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    ketBordism hermitianData U V (change hermitianData u v x) = relabelOutgoing hermitianData (paired v
      ((conjugationFunctor).map u)) (ketBordism hermitianData A B x) := by
  rw [ketBordism, change, ketBordism, relabelOutgoing, relabelBoundary_comp, relabelBoundary_comp]
  erw [Category.assoc, appendEmpty_natural, ← Category.assoc, ← Category.assoc, pair_comp,
    pair_comp, Category.comp_id, Category.id_comp, invDualRho_natural]

end Wormholes.Spatial.Germ.Outward
