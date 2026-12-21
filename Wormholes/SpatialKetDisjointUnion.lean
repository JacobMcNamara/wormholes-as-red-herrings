module

public import Wormholes.SpatialKetBoundary
public import Wormholes.SpatialOutwardEmpty

/-!
# The ket bordism of a disjoint union

Apply (3.31) to each bordism and reorder the boundary components.
The result agrees with applying (3.31) after taking the disjoint
union, since ρ acts separately on the two incoming boundaries.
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

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

def prepare (A : Boundary.{w} Component) : OutgoingIsoClass boundaryFunctor A ≃
    BordismIsoClass boundaryFunctor hermitianData (Boundary.empty Component) A :=
  relabelBoundary (appendEmpty (dual_empty hermitianData) A)

theorem prepare_relabelBoundary (v : A ⟶ B) (x : OutgoingIsoClass boundaryFunctor A) :
    prepare hermitianData B (relabelBoundary v x) = relabelOutgoing hermitianData v (prepare hermitianData
      A x) := by
  rw [prepare, prepare, relabelOutgoing, relabelBoundary_comp, relabelBoundary_comp]
  exact congrArg (fun k => relabelBoundary k x) (appendEmpty_natural (dual_empty hermitianData) v).symm

theorem prepare_pair (unionData : Union boundaryFunctor) (x : OutgoingIsoClass boundaryFunctor A)
    (y : OutgoingIsoClass boundaryFunctor B) :
    unionData.tensor hermitianData (prepare hermitianData A x) (prepare hermitianData B y) =
      relabelIncoming hermitianData (Boundary.unitL (Boundary.empty Component)) (prepare hermitianData
        (A.sum B) (unionData.pair x y)) := by
  rw [Union.tensor, prepare, prepare, unionData.pair_relabelBoundary, relabelIncoming, prepare,
    relabelBoundary_comp, relabelBoundary_comp]
  exact congrArg (fun k => relabelBoundary k (unionData.pair x y)) (empty_shuffle hermitianData A B)

theorem ketBordism_prepare (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    ketBordism hermitianData A B x = prepare hermitianData (B.sum (conjugateBoundary A))
      (relabelBoundary (paired (𝟙 B) (invDualRho hermitianData A)) x) := by
  rw [prepare, ketBordism, relabelBoundary_comp]

def ketTensorMap (A B X Y : Boundary.{w} Component) :
    (B.sum (conjugateBoundary A)).sum (Y.sum (conjugateBoundary X)) ⟶ (B.sum Y).sum (conjugateBoundary
      (A.sum X)) :=
  swapMiddle B (conjugateBoundary A) Y (conjugateBoundary X) ≫ paired (𝟙 (B.sum Y))
    (eqToHom (map_sum hermitianData.bar A X).symm)

theorem shuffle_ketBordism (A B X Y : Boundary.{w} Component) :
    shuffle hermitianData A B X Y ≫ paired (𝟙 (B.sum Y)) (invDualRho hermitianData (A.sum X)) =
    paired (paired (𝟙 B) (invDualRho hermitianData A)) (paired (𝟙 Y) (invDualRho hermitianData X)) ≫
      ketTensorMap hermitianData A B X Y := by
  rw [shuffle, ketTensorMap, Category.assoc, ← Category.assoc (paired _ _), swapMiddle_natural,
    Category.assoc]
  erw [pair_comp, Category.id_comp, invDualRho_sum, show paired (𝟙 B) (𝟙 Y) = 𝟙 (B.sum Y) from pair_id B Y,
    pair_trans,
    Category.id_comp]

theorem ketBordism_pair (unionData : Union boundaryFunctor) (x : BordismIsoClass boundaryFunctor hermitianData
    A B) (y : BordismIsoClass boundaryFunctor hermitianData X Y) :
    relabelIncoming hermitianData (Boundary.unitL (Boundary.empty Component)) (ketBordism hermitianData
      (A.sum X) (B.sum Y) (unionData.tensor hermitianData x y)) =
      relabelOutgoing hermitianData (ketTensorMap hermitianData A B X Y) (unionData.tensor hermitianData
        (ketBordism hermitianData A B x) (ketBordism hermitianData X Y y)) := by
  rw [ketBordism_prepare, ketBordism_prepare, ketBordism_prepare, prepare_pair,
    outgoing_incoming, ← incoming_outgoing,
    ← prepare_relabelBoundary, unionData.pair_relabelBoundary, Union.tensor, relabelBoundary_comp,
      relabelBoundary_comp, shuffle_ketBordism]

end Wormholes.Spatial.Germ.Outward
