module

public import Wormholes.GermOutward
public import Wormholes.SpatialBoundaryOutward
public import Wormholes.SpatialBoundaryComparison

/-!
# Bordisms A ⟶ B via partial duality (3.10)

In §3.1 two representatives of N : A ⟶ B give the same bordism
when they are 𝓧-isomorphic relative to the boundary. To describe
the quotient, regard A as outgoing with the opposite arrow of time.
The outgoing boundary is now B ⊔ A^∨. Changing the identification
at A by u acts on A^∨ by (u^∨)⁻¹. To obtain the ket bordism with
outgoing boundary B ⊔ Ā one also uses the Hermitian structure.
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

/-- The isomorphism class of a bordism relative to the boundary,
with both A and B written as outgoing. -/
abbrev BordismIsoClass (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component) (A B : Boundary.{w} Component) :=
  OutgoingIsoClass boundaryFunctor (B.sum (hermitianData.dual A))

theorem dual_id (A : Boundary.{w} Component) : hermitianData.inverseDualIso (𝟙 A) = 𝟙 (hermitianData.dual A) :=
  (Boundary.map hermitianData.reverseArrowOfTime).map_id A

theorem dual_comp (u : A ⟶ U) (v : U ⟶ X) :
    hermitianData.inverseDualIso (u ≫ v) = hermitianData.inverseDualIso u ≫ hermitianData.inverseDualIso v :=
  (Boundary.map hermitianData.reverseArrowOfTime).map_comp u v

/-- For f : A ⟶ B this gives v ∘ f ∘ u⁻¹ : U ⟶ V. -/
def change (u : A ⟶ U) (v : B ⟶ V) : BordismIsoClass boundaryFunctor hermitianData A B ≃
    BordismIsoClass boundaryFunctor hermitianData U V :=
  relabelBoundary (paired v (hermitianData.inverseDualIso u))

/-- For f : A ⟶ B this gives v ∘ f : A ⟶ V. -/
def relabelOutgoing (v : B ⟶ V) : BordismIsoClass boundaryFunctor hermitianData A B ≃
    BordismIsoClass boundaryFunctor hermitianData A V :=
  relabelBoundary (paired v (𝟙 (hermitianData.dual A)))

/-- For f : A ⟶ B this gives f ∘ u⁻¹ : U ⟶ B. Using u : A ⟶ U
makes the operation covariant in the boundary isomorphism. -/
def relabelIncoming (u : A ⟶ U) : BordismIsoClass boundaryFunctor hermitianData A B ≃
    BordismIsoClass boundaryFunctor hermitianData U B :=
  relabelBoundary (paired (𝟙 B) (hermitianData.inverseDualIso u))

theorem outgoing_as_change (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData v x = change hermitianData (𝟙 A) v x := by
  rw [relabelOutgoing, change, dual_id]

theorem incoming_as_change (u : A ⟶ U) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelIncoming hermitianData u x = change hermitianData u (𝟙 B) x := rfl

theorem change_id (x : BordismIsoClass boundaryFunctor hermitianData A B) : change hermitianData (𝟙 A)
    (𝟙 B) x = x := by
  rw [change, dual_id, paired, pair_id, relabelBoundary_id]

theorem change_comp (u : A ⟶ U) (v : B ⟶ V) (p : U ⟶ X) (q : V ⟶ Y) (x : BordismIsoClass boundaryFunctor
    hermitianData A B) :
    change hermitianData p q (change hermitianData u v x) = change hermitianData (u ≫ p) (v ≫ q) x := by
  rw [change, change, change, relabelBoundary_comp, pair_comp, dual_comp]

theorem incoming_outgoing (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelIncoming hermitianData u (relabelOutgoing hermitianData v x) = change hermitianData u v x := by
  rw [incoming_as_change, outgoing_as_change, change_comp, Category.id_comp, Category.comp_id]

theorem outgoing_incoming (u : A ⟶ U) (v : B ⟶ V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData v (relabelIncoming hermitianData u x) = change hermitianData u v x := by
  rw [outgoing_as_change, incoming_as_change, change_comp, Category.id_comp, Category.comp_id]

theorem outgoing_id (x : BordismIsoClass boundaryFunctor hermitianData A B) : relabelOutgoing hermitianData
    (𝟙 B) x = x := by
  rw [outgoing_as_change, change_id]

theorem outgoing_comp (v : B ⟶ V) (q : V ⟶ Y) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    relabelOutgoing hermitianData q (relabelOutgoing hermitianData v x) = relabelOutgoing hermitianData (v ≫
      q) x := by
  rw [outgoing_as_change, outgoing_as_change, outgoing_as_change, change_comp, Category.comp_id]

theorem change_heq (h : A = U) (k : B = V) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    HEq (change hermitianData (eqToHom h) (eqToHom k) x) x := by
  subst U V
  exact heq_of_eq (change_id hermitianData x)

theorem outgoing_fixed (p : RegionIndex) (c : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj p) (v : B ⟶ B) :
    relabelOutgoing hermitianData v (present p c) = present p c ↔
      ∃ f : p ⟶ p, c ≫ boundaryFunctor.map f ≫ inv c = paired v (𝟙 (hermitianData.dual A)) :=
  relabelBoundary_fixed_iff p c _

end Wormholes.Spatial.Germ.Outward
