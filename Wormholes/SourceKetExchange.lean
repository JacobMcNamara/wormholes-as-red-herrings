module

public import Wormholes.SpatialOutwardDagger

/-!
# Exchanging the two outputs of a ket (Proposition A.5)

For N : A ⟶ B write |N⟩_Bord : ∅ ⟶ B ⊔ Ā for (3.31). The Pin⁺
correction to (A.32) at 𝒪 = N†, with the symmetry displayed, is

    |(N†)̄⟩_Bord = (1 ⊔ θ_B) ∘ s_{B,Ā} ∘ |N⟩_Bord.

Here we identify the double conjugate of B with B. The proof
`ketBordism_exchange_twist` keeps this equality transport explicit.
The twist on B cancels the Koszul sign on a pair of odd states.
The symmetry of the tensor product itself remains graded.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair_comp swap swap_trans swap_square)

universe w u v i j
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B : Boundary.{w} Component}

local notation "ρ" => hermitianData.rhoAt rfl
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

theorem ketBordism_dualizeInput (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    ketBordism hermitianData A B x = relabelOutgoing hermitianData (paired (𝟙 B) (invDualRho hermitianData A))
      (dualizeInput hermitianData A B x) :=
  (relabelBoundary_comp _ _ x).symm.trans (dualizeInput_relabelBoundary hermitianData (paired (𝟙 B)
    (invDualRho hermitianData A)) x)

private theorem eta_leg (A : Boundary.{w} Component) :
    hermitianData.eta (conjugateBoundary A) ≫ hermitianData.inverseDualIso (Groupoid.inv (ρ A)) ≫
      invDualRho hermitianData A = 𝟙 (conjugateBoundary A) := by
  rw [invDualRho, ← Category.assoc (hermitianData.inverseDualIso _), ← dual_comp, Groupoid.inv_comp, dual_id,
    Category.id_comp, Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl]

private theorem twistAt_leg (A : Boundary.{w} Component) :
    Groupoid.inv (ρ A) ≫ hermitianData.twistAt rfl A = invDualRho hermitianData (conjugateBoundary A) := by
  rw [Boundary.HermitianData.twistAt, Category.assoc, ← Category.assoc, Groupoid.inv_comp,
    Category.id_comp]
  rfl

variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

/-- The ket of the adjoint and the ket of the conjugate, with the
suppressed symmetry and double-conjugation comparison displayed. -/
theorem ketBordism_dagger (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData (swap A (conjugateBoundary B) ≫ paired (𝟙 (conjugateBoundary B))
      (hermitianData.twistAt rfl A)) (ketBordism hermitianData B A (dagger hermitianData hermitianLaws
      regionConjugation x)) =
      ketBordism hermitianData (conjugateBoundary A) (conjugateBoundary B)
        (bar hermitianData hermitianLaws regionConjugation x) := by
  rw [ketBordism_dualizeInput, dagger, dualizeInput_change, dualizeInput_reverse, ketBordism_dualizeInput]
  simp only [outgoing_comp, Category.assoc]
  erw [← Category.assoc (paired _ _), pair_comp, Category.id_comp,
    ← Category.assoc (paired _ _), pair_comp, Category.comp_id, Category.assoc (hermitianData.eta _),
    eta_leg, ← Category.assoc (paired _ _), swap_trans, ← Category.assoc,
    ← Category.assoc, swap_square,
    Category.id_comp, pair_comp, Category.comp_id, twistAt_leg]

theorem ketBordism_exchange (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData (swap B (conjugateBoundary A) ≫ paired (𝟙 (conjugateBoundary A))
      (hermitianData.twistAt rfl B)) (ketBordism hermitianData A B x) =
      ketBordism hermitianData (conjugateBoundary B) (conjugateBoundary A)
        (bar hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws
        regionConjugation x)) := by
  have e := ketBordism_dagger hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws
    regionConjugation x)
  rwa [dagger_involutive] at e

/-- Exchange the outputs, apply θ_B on B and identify the target
using the identity ρ_{B̄^∨} ∘ ρ_B = id_B. -/
theorem ketBordism_exchange_twist (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData (paired (𝟙 (conjugateBoundary A))
      (hermitianData.doubleRho rfl hermitianLaws.comm B))
      (relabelOutgoing hermitianData (swap B (conjugateBoundary A) ≫ paired (𝟙 (conjugateBoundary A))
        (Boundary.twist hermitianData.twistIso B)) (ketBordism hermitianData A B x)) =
        ketBordism hermitianData (conjugateBoundary B) (conjugateBoundary A)
          (bar hermitianData hermitianLaws regionConjugation (dagger hermitianData hermitianLaws
          regionConjugation x)) := by
  rw [← ketBordism_exchange, hermitianData.twistAt_eq_twist_doubleRho rfl hermitianLaws.comm
    hermitianLaws.doubleRho_id, outgoing_comp,
    Category.assoc, pair_comp, Category.comp_id]

end Wormholes.Spatial.Germ.Outward
