module

public import Wormholes.BUExtendedFunctor
public import Wormholes.BUExtendedManifoldTotal

/-!
# Generation of the extended Hilbert spaces from geometric boundaries

Use all arrows from an embedded label so that the generators are stable
under postcomposition. The family is total even for arbitrary support
projections and arbitrary sets of summands.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

attribute [local irreducible] embedding extendedMap

/-- An incoming arrow from a geometric boundary carrying a vector. -/
structure Incoming (X : CBU.{w} bordisms partitionFunction traceFolds) where
  manifold : Obj
  hom : embedding.{w}.obj (⟨manifold⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ X
  vec : extendedSpace sectors cylinders (embedding.{w}.obj (⟨manifold⟩ : CBUvN bordisms partitionFunction
    traceFolds))

def incomingVector (X : CBU.{w} bordisms partitionFunction traceFolds) (a : Incoming sectors cylinders X) :
    extendedSpace sectors cylinders X :=
  extendedMap sectors cylinders a.hom a.vec

def incomingPost (f : X ⟶ Y) (a : Incoming sectors cylinders X) : Incoming sectors cylinders Y :=
  ⟨a.manifold, a.hom ≫ f, a.vec⟩

theorem incomingVector_post (f : X ⟶ Y) (a : Incoming sectors cylinders X) :
    incomingVector sectors cylinders Y (incomingPost sectors cylinders f a) = extendedMap sectors cylinders f
      (incomingVector sectors cylinders X a) := by
  change extendedMap sectors cylinders (a.hom ≫ f) a.vec = _
  rw [extendedMap_comp]
  rfl

theorem extendedMap_inner (f : X ⟶ V) (g : Y ⟶ V)
    (x : extendedSpace sectors cylinders X) (y : extendedSpace sectors cylinders Y) :
    inner ℂ (extendedMap sectors cylinders f x) (extendedMap sectors cylinders g y) =
      inner ℂ (extendedMap sectors cylinders (f ≫ dagger g) x) y := by
  rw [extendedMap_comp, ContinuousLinearMap.comp_apply, extendedMap_dagger,
    ContinuousLinearMap.adjoint_inner_left]

theorem extendedMap_inner_zero (f : X ⟶ Y) (z : extendedSpace sectors cylinders Y)
    (h : ∀ x, inner ℂ (extendedMap sectors cylinders f x) z = 0) :
    extendedMap sectors cylinders (dagger f) z = 0 := by
  rw [extendedMap_dagger]
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact h _

theorem incomingVector_dense (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (Submodule.span ℂ (Set.range (incomingVector sectors cylinders X))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices (Submodule.span ℂ (Set.range (incomingVector sectors cylinders X)))ᗮ = ⊥ by
    rw [this, Submodule.bot_orthogonal_eq_top]
  apply eq_bot_iff.mpr
  intro z hz
  apply extendedManifold_total sectors cylinders X z
  intro i
  apply extendedMap_inner_zero
  intro x
  exact (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span
    ⟨⟨(X.ambient.summandObject i).obj, X.summandToImage i, x⟩, rfl⟩)

end Wormholes.TracePairingData.CBU
