module

public import Wormholes.SpatialAntiunitarySquare
public import Wormholes.SpatialHermitianFamily
public import Wormholes.BordismIdentities

/-!
# Changing the incoming boundary identification in (3.31)

Naturality of the Hermitian structure ρ_A and of η_A⁻¹ ∶ A^∨∨ → A
gives the action on the Ā component of the ket bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open Filter
open scoped Topology

open CategoryTheory TracePairingData
open Wormholes.Spatial

universe w u v c r a

variable {Component : Type u} [Groupoid.{v} Component]
  {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,r} Closed (Boundary.{w} Component)} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  {hermitianData : HermitianData Component} {he : bordisms.empty = empty Component} {hs : bordisms.disj = sum}
  {post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z}
  {δ : ∀ A, ComponentwiseIso A (bordisms.bar (bordisms.bar A))}
  (partialDuality : hermitianData.PartialDuality he hs post δ ht J)
  (e : bordisms.bar = (map hermitianData.bar).obj)
  (E : (hermitianData.ops he hs post δ ht J).BoundaryGeometry.{a}) (g : Compatible partialDuality e E)
  (A : Boundary.{w} Component)

open TracePairingData.CBU
local notation "boundaryOps" => hermitianData.ops he hs post δ ht J
local notation "hermitianOnBoundaries" => hermitianStructure partialDuality e E g

theorem eta_natural (hermitianData : HermitianData Component) {A D : Boundary.{w} Component} (v : A ⟶ D) :
    v ≫ hermitianData.eta D = hermitianData.eta A ≫ hermitianData.inverseDualIso (hermitianData.inverseDualIso
      v) := by
  erw [eta, eta, inverseDualIso, inverseDualIso, map_involutive_arrow hermitianData.reverseArrowOfTime
    hermitianData.reverseArrowOfTime_sq,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rfl

theorem action_eta_inv :
    E.action.inv (hermitianData.eta A) = eqToHom (hermitianData.dual_sq A) := by
  apply (cancel_epi (hermitianData.eta A)).mp
  refine (show hermitianData.eta A ≫ E.action.inv (hermitianData.eta A) = 𝟙 A from E.action.inv_comp _).trans ?_
  rw [eta, eqToHom_trans]
  rfl

theorem eta_inv_natural {A D : Boundary.{w} Component} (v : A ⟶ D) :
    (boundaryOps).comp (E.action.inv (hermitianData.eta D)) (hermitianData.inverseDualIso (hermitianData.inverseDualIso
      v)) =
      (boundaryOps).comp v (E.action.inv (hermitianData.eta A)) := by
  change hermitianData.inverseDualIso (hermitianData.inverseDualIso v) ≫ E.action.inv (hermitianData.eta D) =
    E.action.inv (hermitianData.eta A) ≫ v
  erw [action_eta_inv, action_eta_inv, inverseDualIso, inverseDualIso,
    map_involutive_arrow hermitianData.reverseArrowOfTime hermitianData.reverseArrowOfTime_sq,
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

include partialDuality g in
theorem ketBordism_incoming {A D F : Boundary.{w} Component} (u : ComponentwiseIso A D)
    (v : ComponentwiseIso (bordisms.bar A) (bordisms.bar D))
    (h : u ≫ hermitianData.rhoAt e D = hermitianData.rhoAt e A ≫ hermitianData.inverseDualIso v)
      (f : bordisms.Hom A F) :
    bordisms.ketBordism D F ((boundaryOps).pre u f) =
      (boundaryOps).post ((boundaryOps).pair ((boundaryOps).ident F) v) (bordisms.ketBordism A F f) := by
  have hr : (boundaryOps).comp (hermitianData.rhoAt e D) u = (boundaryOps).comp (hermitianData.inverseDualIso v)
    (hermitianData.rhoAt e A) := h
  erw [(hermitianOnBoundaries).ket, ← E.action.pre_comp, hr, E.action.pre_comp, (hermitianOnBoundaries).dualizeInput_pre, (hermitianOnBoundaries).ket,
    ← E.action.comp, ← E.carrier.pair_comp, E.carrier.ident_comp,
    ← E.action.comp, ← E.carrier.pair_comp, E.carrier.ident_comp,
    eta_inv_natural E v]
  rfl

end Wormholes.Spatial.Boundary.HermitianData
