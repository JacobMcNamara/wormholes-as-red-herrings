module

public import Wormholes.SpatialKetNaturality
public import Wormholes.SpatialHermitianEquations
public import Wormholes.SpatialBoundaryBarSum

/-!
# Exchanging the outputs of the ket (Appendix A)

In the Pin⁺ convention ρ_{B̄^∨} ∘ ρ_B = id_B and
(ρ_{B̄}^∨)⁻¹ ∘ ρ_B = θ_B. Thus the ket of the conjugate of N† is
obtained from |N⟩_Bord by exchanging the outputs and applying θ_B
to the B output, as in (A.32) with the Pin⁺ correction.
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
  (hermitianLaws : hermitianData.HermitianLaws) (e : bordisms.bar = (map hermitianData.bar).obj)

local notation "boundaryOps" => hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht J

variable (partialDuality : hermitianData.PartialDuality he hs post (hermitianData.doubleRho e
  hermitianLaws.comm) ht J)
  (E : (hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht J).BoundaryGeometry.{a})
    (g : Compatible partialDuality e E)

local notation "hermitianOnBoundaries" => hermitianStructure partialDuality e E g

theorem actual_double (A : Boundary.{w} Component) :
    (hermitianOnBoundaries).doubleRho (fun X => eqToHom (hermitianData.commute_at e hermitianLaws.comm X)) A = (boundaryOps).double A := by
  change ((hermitianData.rhoAt e A ≫ hermitianData.rhoAt e (hermitianData.dual (bordisms.bar A))) ≫
    (map hermitianData.reverseArrowOfTime).map (eqToHom (hermitianData.commute_at e hermitianLaws.comm
      (bordisms.bar A)))) ≫
      E.action.inv (hermitianData.eta (bordisms.bar (bordisms.bar A))) =
        hermitianData.doubleRho e hermitianLaws.comm A
  erw [action_eta_inv, eqToHom_map, Category.assoc _ (eqToHom _), eqToHom_trans]
  rfl

theorem doubleRho_eq_twist_twistAt (A : Boundary.{w} Component) :
    (boundaryOps).double A = (boundaryOps).comp ((hermitianOnBoundaries).inverseDualCompRho A) ((boundaryOps).twist A) := by
  change hermitianData.doubleRho e hermitianLaws.comm A = twist hermitianData.twistIso A ≫
    hermitianData.twistAt e A
  rw [hermitianData.twistAt_eq_twist_doubleRho e hermitianLaws.comm hermitianLaws.doubleRho_id, ← Category.assoc]
  have hi : (twist hermitianData.twistIso A : A ⟶ A) ≫ twist hermitianData.twistIso A = 𝟙 A :=
    twist_invol hermitianData.twistIso (fun X => Iso.ext (hermitianLaws.square X)) A
  rw [hi, Category.id_comp]

include partialDuality g in
theorem exchange_arrows {A D : Boundary.{w} Component} (f : bordisms.Hom A D) :
    (boundaryOps).post ((boundaryOps).pair ((boundaryOps).ident (bordisms.bar A)) ((boundaryOps).double D))
      ((boundaryOps).post ((boundaryOps).twistedSwap D (bordisms.bar A)) (bordisms.ketBordism A D f)) =
      bordisms.ketBordism (bordisms.bar D) (bordisms.bar A) (J.conj (bordisms.dag f)) := by
  erw [Bordisms.HermitianStructure.twisted_swap E, ← E.action.comp, ← E.carrier.pair_comp,
    E.carrier.ident_comp, doubleRho_eq_twist_twistAt hermitianLaws e partialDuality E g, E.carrier.comp_assoc,
      E.twist_invol,
    E.carrier.comp_ident]
  exact (hermitianOnBoundaries).ket_exchange_inverseDualCompRho f

include partialDuality g in
theorem exchange (A : Boundary.{w} Component) (f : bordisms.Hom A A) :
    (boundaryOps).post ((boundaryOps).exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (J.conj (bordisms.dag f)) :=
  (hermitianOnBoundaries).exchange (doubleRho_eq_twist_twistAt hermitianLaws e partialDuality E g) A f

theorem rhoAt_natural (hermitianData : HermitianData Component) {barObj : Boundary.{w} Component →
    Boundary.{w} Component}
    (e : barObj = (map hermitianData.bar).obj) {A D : Boundary.{w} Component} (u : A ⟶ D) :
    u ≫ hermitianData.rhoAt e D = hermitianData.rhoAt e A ≫ hermitianData.inverseDualIso
      (barChange hermitianData.bar e u) := by
  subst barObj
  have hr (X : Boundary.{w} Component) : hermitianData.rhoAt rfl X = rhoFamily hermitianData.bar
    hermitianData.reverseArrowOfTime hermitianData.rho X :=
    Category.comp_id _
  rw [hr, hr, barChange, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact rhoFamily_natural hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho u

include partialDuality g in
theorem ketBordism_pre {A D F : Boundary.{w} Component} (u : ComponentwiseIso A D) (f : bordisms.Hom A F) :
    bordisms.ketBordism D F ((boundaryOps).pre u f) =
      (boundaryOps).post ((boundaryOps).pair ((boundaryOps).ident F) (barChange hermitianData.bar e u)) (bordisms.ketBordism A F f) :=
  ketBordism_incoming partialDuality e E g u _ (hermitianData.rhoAt_natural e u) f

end Wormholes.Spatial.Boundary.HermitianData
