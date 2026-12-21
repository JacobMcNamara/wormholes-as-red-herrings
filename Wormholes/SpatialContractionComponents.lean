module

public import Wormholes.SpatialContractionNaturality
public import Wormholes.SpatialContractionDisjointUnion
public import Wormholes.SpatialOutwardSixEmpty
public import Wormholes.SpatialBoundaryInduction

/-!
# Testing one boundary component at a time

The empty case follows from the closed Gram identity. Combining two
families uses the triple permutation. Passing to an isomorphic family
uses the arbitrary-arrow identity, so the proof needs no assumption
about conjugating a cylinder by an arbitrary change of labels.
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
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

variable (h : gluing.Coherent)
local notation "geometryOfBoundaries" => gluing.geometry K ht hc h

def ShortAt (A : Boundary.{w} Component) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ gluing.six K A r = K.cyl A (6*r)

omit [TopologicalSpace Closed] in
theorem short_empty : gluing.ShortAt K (emptyBoundary) :=
  fun ε hε => ⟨ε/2, half_pos hε, half_lt_self hε, gluing.six_empty K _ (half_pos hε)⟩

theorem short_iff_left (A : Boundary.{w} Component) :
    gluing.ShortAt K A ↔ ((geometryOfBoundaries).leftContraction A).CylinderIdentity := by
  rw [← (geometryOfBoundaries).short_iff_test]
  refine forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun hr => ?_
  rw [gluing.six_eq K ht hc h A r hr]
  rfl

include ht hc h

theorem short_iff_loop (A : Boundary.{w} Component) :
    gluing.ShortAt K A ↔ gluing.LoopLaw A :=
  (gluing.short_iff_left K ht hc h A).trans (gluing.cylinderIdentity_iff_loops K ht hc h)

theorem short_move (u : A ⟶ B) (ha : gluing.ShortAt K A) : gluing.ShortAt K B :=
  (gluing.short_iff_loop K ht hc h B).mpr
    (gluing.loop_move u ((gluing.short_iff_loop K ht hc h A).mp ha))

theorem loop_six (A : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    gluing.loopAt (K.cyl A r) (K.cyl A r) = gluing.six K A r :=
  gluing.six_eq K ht hc h A r hr

theorem short_all (ha : gluing.ShortAt K A) (r : ℝ) (hr : 0 < r) :
    gluing.six K A r = K.cyl A (6*r) := by
  have hs := (gluing.short_iff_left K ht hc h A).mp ha
  rw [← gluing.six_eq K ht hc h A r hr, show 6*r = r+r+((r+r)+(r+r)) by ring]
  exact hs r r hr hr

theorem six_sum (A B : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    gluing.six K (A.sum B) r = t (gluing.six K A r) (gluing.six K B r) := by
  have hcyl : K.cyl (A.sum B) r = t (K.cyl A r) (K.cyl B r) :=
    K.collars_pair ht A B r hr
  erw [← gluing.loop_six K ht hc h _ _ hr, hcyl, gluing.loop_pair h,
    gluing.loop_six K ht hc h _ _ hr, gluing.loop_six K ht hc h _ _ hr]

theorem short_add (ha : gluing.ShortAt K A) (hb : gluing.ShortAt K B) : gluing.ShortAt K (A.sum B) := by
  intro ε hε
  let r := ε/2
  have hr : 0 < r := half_pos hε
  refine ⟨r,hr,half_lt_self hε,?_⟩
  rw [gluing.six_sum K ht hc h A B r hr, gluing.short_all K ht hc h ha r hr, gluing.short_all K ht hc h hb r hr]
  exact (K.collars_pair ht A B (6*r) (by positivity)).symm

theorem pieces_iff_local :
    (∀ X : Component, gluing.ShortAt K (Boundary.singleton X)) ↔ gluing.ShortCylinderContraction K := by
  constructor
  · intro hp
    exact Boundary.family_induction (gluing.ShortAt K) (gluing.short_empty K) hp
      (fun _ _ => gluing.short_add K ht hc h) (gluing.short_move K ht hc h)
  · exact fun h X => h (Boundary.singleton X)

theorem pieces_iff_tests :
    (∀ X : Component, gluing.ShortAt K (Boundary.singleton X)) ↔
      Bordisms.CylinderContractions (gluing.geometry K ht hc h) :=
  (gluing.pieces_iff_local K ht hc h).trans (gluing.local_iff_tests K ht hc h)

end BordismGluing

end Wormholes.Spatial.Germ.Outward
