module

public import Wormholes.SpatialContractionBordisms
public import Wormholes.SpatialOutwardInterchange
public import Wormholes.SpatialOutwardTriple
public import Wormholes.SpatialOutwardMiddleUnit

/-!
# The six-piece comparison respects disjoint union

Regrouping moves both spectators to the right and places the two
outputs of the ket bordism on the left. The change on the sewn boundary disappears
together with the matching change on the opposite side.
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
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}


variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
local notation "emptyBoundary" => Boundary.empty Component
local notation "t" => Union.tensor unionData hermitianData

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)

variable (h : gluing.Coherent)

include h in
theorem grouped (f a : BordismIsoClass boundaryFunctor hermitianData A A)
    (g c : BordismIsoClass boundaryFunctor hermitianData B B) :
    relabelIncoming hermitianData (swapMiddle (emptyBoundary) A (emptyBoundary) B)
        (relabelOutgoing hermitianData (triplePair hermitianData A B) (t (t (ketBordism hermitianData A A f) a)
          (t (ketBordism hermitianData B B g) c))) =
      relabelIncoming hermitianData (paired (Boundary.unitL (emptyBoundary)) (𝟙 (A.sum B)))
        (t (ketBordism hermitianData (A.sum B) (A.sum B) (t f g)) (t a c)) := by
  have hx {I J U V : Boundary.{w} Component} (u : I ⟶ U) (v : J ⟶ V) (x : BordismIsoClass boundaryFunctor
    hermitianData I J) :
      relabelIncoming hermitianData u (relabelOutgoing hermitianData v x) = relabelOutgoing hermitianData v
        (relabelIncoming hermitianData u x) := by rw [incoming_outgoing, outgoing_incoming]
  rw [triplePair, ← outgoing_comp, hx, incoming_outgoing, unionData.tensor_middle hermitianData h.symmetric
    h.associative,
    ← unionData.tensor_incoming, ketBordism_pair, incoming_as_change hermitianData (𝟙 (A.sum B)), change_id,
    ← unionData.tensor_outgoing, outgoing_id]

theorem grouped_unit (a : BordismIsoClass boundaryFunctor hermitianData A A)
    (c : BordismIsoClass boundaryFunctor hermitianData B B) :
    relabelOutgoing hermitianData (swapMiddle (emptyBoundary) A (emptyBoundary) B)
        (t (relabelOutgoing hermitianData (Boundary.unitL A) a) (relabelOutgoing hermitianData
          (Boundary.unitL B) c)) =
      relabelOutgoing hermitianData (paired (Boundary.unitL (emptyBoundary)) (𝟙 (A.sum B)))
        (relabelOutgoing hermitianData (Boundary.unitL (A.sum B)) (t a c)) := by
  rw [unionData.tensor_outgoing, outgoing_comp, outgoing_comp, middle_unit]

include h in
theorem inserted_pair (f a : BordismIsoClass boundaryFunctor hermitianData A A)
    (g c : BordismIsoClass boundaryFunctor hermitianData B B) :
    relabelOutgoing hermitianData (triplePair hermitianData A B) (t (gluing.inserted f a)
      (gluing.inserted g c)) =
      gluing.inserted (t f g) (t a c) := by
  rw [inserted, inserted, inserted, gluing.interchange, ← gluing.outgoing,
    ← gluing.comp_relabel (swapMiddle (emptyBoundary) A (emptyBoundary) B), gluing.grouped h, grouped_unit,
      gluing.comp_relabel]

include h in
theorem loop_pair (f a : BordismIsoClass boundaryFunctor hermitianData A A)
    (g c : BordismIsoClass boundaryFunctor hermitianData B B) :
    gluing.loopAt (t f g) (t a c) = t (gluing.loopAt f a) (gluing.loopAt g c) := by
  rw [loopAt, ← gluing.inserted_pair h, outgoing_comp, ← triplePair_reverse, ← outgoing_comp,
    ← unionData.tensor_outgoing, outgoing_as_change, dagger_change, ← incoming_as_change, gluing.comp_relabel,
    dagger_tensor hermitianData hermitianLaws regionConjugation unionData
      gluing.conjugationDisjointUnion, ← gluing.interchange]
  rfl

end BordismGluing

end Wormholes.Spatial.Germ.Outward
