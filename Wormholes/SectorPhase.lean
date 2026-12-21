module

public import Wormholes.InsertionPhase
public import Wormholes.SectorInsertions
public import Wormholes.UnitExchangeEquations

/-!
# Sector phases on tensor products and signed degrees
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams

variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}

/-- A phase preserved by the first factor is preserved after tensoring
with any independent diagram system. -/
theorem Preserves.prefix {diagrams₁ : MorphismDiagrams X E x} {s : ι → ℂ}
    (h : diagrams₁.Preserves s) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
      MorphismDiagrams Y B y) :
    (diagrams₁.tensor symmetricLaws diagrams₂).Preserves (fun a => s a.1) := by
  intro ⟨i,k⟩ ⟨j,l⟩ hne M hM
  refine diagrams₁.tensor_induction symmetricLaws diagrams₂ hM (p := fun M => M = 0) ?_ rfl ?_ ?_
  · intro A hA B _
    rw [h i j hne A hA]
    simp
  · intro A B hA hB
    rw [hA, hB, add_zero]
  · intro c A hA
    rw [hA, smul_zero]

end MorphismDiagrams

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

open MorphismDiagrams

private theorem phase_eq_of_degree (e : ℂ) (he : e ^ 2 = 1)
    (a b n m : ℕ) (h : n + b = m + a) : e ^ (a+n) = e ^ (b+m) := by
  have hev (j : ℕ) : e ^ (2*j) = 1 := by
    rw [pow_mul, he, one_pow]
  calc
    e ^ (a+n) = e ^ (a+n+2*b) := by symm; rw [pow_add, hev, mul_one]
    _ = e ^ (b+m+2*a) := by congr 1; omega
    _ = e ^ (b+m) := by rw [pow_add, hev, mul_one]

/-- A square-one phase depends only on the signed degree of a singleton
system, and hence is constant across its nonzero matrix spaces. -/
theorem singleton_preserves (i : sectors.Index) (e : ℂ) (he : e ^ 2 = 1) :
    (symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i).diagrams.Preserves
      (fun a => e ^ (a.1 + a.2)) := by
  change (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi
    (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh).Preserves _
  intro ⟨a,n⟩ ⟨b,m⟩ hne M hM
  have hoff : n + b ≠ m + a := fun h => hne (phase_eq_of_degree e he a b n m h)
  obtain ⟨f,hf⟩ := ((symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi
    (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh).mem_matrixSpace _ _ M).mp hM
  rw [symmetricLaws.mixedPowerDiagrams_off sectors unitorLaws twistLaws i tri hi
    (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh
    b a n m hoff, Submodule.mem_bot] at hf
  exact congrArg Prod.fst hf

/-- Inserting a positive letter increases the total degree by one. -/
theorem singleton_shift (i : sectors.Index) (e : ℂ) (w : Fin (sectors.d cylinders i) → ℂ)
    (a : ℕ × ℕ) :
    let insertions := symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i
    let b := (insertions.action i (Finset.mem_singleton_self i) w).withFactor a
    e ^ (b.1+b.2) = e * e ^ (a.1+a.2) := by
  change e ^ (a.1+(a.2+1)) = e * e ^ (a.1+a.2)
  rw [← Nat.add_assoc, pow_succ, mul_comm]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
