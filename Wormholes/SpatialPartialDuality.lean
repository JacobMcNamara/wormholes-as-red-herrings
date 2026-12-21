module

public import Wormholes.SpatialOutwardEnds
public import Wormholes.SpatialOutwardFunctor

/-!
# Partial duality of bordisms, (3.9)–(3.10)

View the incoming A in N : A ⟶ B as an outgoing A^∨. This gives
a bordism ∅ ⟶ B ⊔ A^∨ with the same underlying spacetime. In
the representation by all outgoing components the only change is
the identification with the empty component. The operation `reverse`
gives N^∨ : B^∨ ⟶ A^∨.

To obtain the ket in (3.31) we also use the Hermitian structure.
See `ketBordism` in SpatialKetBordism.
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

theorem dual_empty : hermitianData.dual (Boundary.empty.{w} Component) = Boundary.empty Component :=
    map_empty hermitianData.reverseArrowOfTime

theorem dual_twice (v : B ⟶ V) :
    hermitianData.inverseDualIso (hermitianData.inverseDualIso v) = eqToHom (hermitianData.dual_sq B) ≫ v ≫
      hermitianData.eta V :=
  Boundary.map_involutive_arrow hermitianData.reverseArrowOfTime hermitianData.reverseArrowOfTime_sq v

theorem eta_trans (v : B ⟶ V) :
    hermitianData.eta B ≫ hermitianData.inverseDualIso (hermitianData.inverseDualIso v) = v ≫
      hermitianData.eta V := by
  rw [dual_twice, Boundary.HermitianData.eta, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]

def dualizeInput (A B : Boundary.{w} Component) :
    BordismIsoClass boundaryFunctor hermitianData A B ≃ BordismIsoClass boundaryFunctor hermitianData
      (Boundary.empty Component) (B.sum (hermitianData.dual A)) :=
  relabelBoundary (appendEmpty (dual_empty hermitianData) (B.sum (hermitianData.dual A)))

theorem dualizeInput_relabelBoundary {W : Boundary.{w} Component} (v : B.sum (hermitianData.dual A) ⟶ W)
    (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelBoundary (appendEmpty (dual_empty hermitianData) W) (relabelBoundary v x) =
      relabelOutgoing hermitianData v (dualizeInput hermitianData A B x) := by
  rw [relabelOutgoing, dualizeInput, relabelBoundary_comp, relabelBoundary_comp]
  exact congrArg (fun k => relabelBoundary k x) (appendEmpty_natural (dual_empty hermitianData) v).symm

theorem dualizeInput_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dualizeInput hermitianData U V (change hermitianData u v x) =
      relabelOutgoing hermitianData (paired v (hermitianData.inverseDualIso u))
        (dualizeInput hermitianData A B x) :=
  dualizeInput_relabelBoundary hermitianData (paired v (hermitianData.inverseDualIso u)) x

theorem dualizeInput_outgoing (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dualizeInput hermitianData A V (relabelOutgoing hermitianData v x) =
      relabelOutgoing hermitianData (paired v (𝟙 (hermitianData.dual A))) (dualizeInput hermitianData A B x) :=
  dualizeInput_relabelBoundary hermitianData (paired v (𝟙 (hermitianData.dual A))) x

theorem dualizeInput_incoming (u : A ⟶ U) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dualizeInput hermitianData U B (relabelIncoming hermitianData u x) =
      relabelOutgoing hermitianData (paired (𝟙 B) (hermitianData.inverseDualIso u))
        (dualizeInput hermitianData A B x) :=
  dualizeInput_relabelBoundary hermitianData (paired (𝟙 B) (hermitianData.inverseDualIso u)) x

def reverseMap (A B : Boundary.{w} Component) :
    B.sum (hermitianData.dual A) ⟶ (hermitianData.dual A).sum (hermitianData.dual (hermitianData.dual B)) :=
  Boundary.swap B (hermitianData.dual A) ≫ paired (𝟙 (hermitianData.dual A)) (hermitianData.eta B)

def reverse (A B : Boundary.{w} Component) :
    BordismIsoClass boundaryFunctor hermitianData A B ≃ BordismIsoClass boundaryFunctor hermitianData
      (hermitianData.dual B) (hermitianData.dual A) :=
  relabelBoundary (reverseMap hermitianData A B)

theorem dualizeInput_reverse (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    dualizeInput hermitianData (hermitianData.dual B) (hermitianData.dual A) (reverse hermitianData A B x) =
      relabelOutgoing hermitianData (paired (𝟙 (hermitianData.dual A)) (hermitianData.eta B))
        (relabelOutgoing hermitianData (Boundary.swap B (hermitianData.dual A))
          (dualizeInput hermitianData A B x)) := by
  rw [outgoing_comp]
  exact dualizeInput_relabelBoundary hermitianData (reverseMap hermitianData A B) x

theorem reverse_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    reverse hermitianData U V (change hermitianData u v x) =
      change hermitianData (hermitianData.inverseDualIso v) (hermitianData.inverseDualIso u)
        (reverse hermitianData A B x) := by
  rw [reverse, change, reverse, change, relabelBoundary_comp, relabelBoundary_comp]
  unfold reverseMap
  erw [← Category.assoc, swap_trans, Category.assoc, Category.assoc, pair_trans, pair_trans,
    Category.comp_id, Category.id_comp, eta_trans]

end Wormholes.Spatial.Germ.Outward
