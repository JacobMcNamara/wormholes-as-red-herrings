module

import EuclideanSemigroup.Injectivity
public import Wormholes.BoundaryMultiplier
public import Wormholes.SectorDimension

/-!
# One cylinder determines a morphism in 𝒞_BU^vN

Right composition with C_A(t), t > 0, is injective on
𝒞_BU^HS(A → B). A morphism in 𝒞_BU^vN(A → B) is determined by
its action on the ket of one C_A(t). In particular, to compare
the actions of u and v on all cylinders at A it suffices to
compare their actions at one positive value of t.
-/

@[expose] public section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}

section
variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
  bordisms.CylinderSemigroup)

/-- Subdivision propagates a kernel vector to arbitrarily short
cylinders, whose right action converges strongly to the identity. -/
theorem right_cylinder_injective (A B : Obj) (t : ℝ) (ht : 0 < t) :
    Function.Injective (right partitionFunction traceFolds B (cylinders.cyl A t)) := by
  refine EuclideanSemigroup.injective (fun s => right partitionFunction traceFolds B (cylinders.cyl A s)) ?_ ?_
    (right_cylinder_strong partitionFunction traceFolds cylinders A B) t ht
  · intro s u hs hu
    rw [add_comm s u, cylinders.add A u s hu hs, right_comp, ContinuousLinearMap.mul_def]
  · intro s hs
    change (right partitionFunction traceFolds B (cylinders.cyl A s)).adjoint =
      right partitionFunction traceFolds B (cylinders.cyl A s)
    rw [right_adjoint, cylinders.self A s hs]

/-- A single positive cylinder is a separating vector at the source
for the family of all double-commutant arrows to any fixed target. -/
theorem inBicommutant_ext_one_cyl {A B : Obj} {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction
    A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hW : InBicommutant partitionFunction
      traceFolds leftFamily₂) (t : ℝ) (ht : 0 < t)
    (he : leftFamily₁ A (bordisms.ket partitionFunction (cylinders.cyl A t)) = leftFamily₂ A (bordisms.ket
      partitionFunction (cylinders.cyl A t))) : leftFamily₁ = leftFamily₂ := by
  refine inBicommutant_ext_cyl partitionFunction traceFolds cylinders hT hW ?_
  intro s hs
  apply right_cylinder_injective partitionFunction traceFolds cylinders A B t ht
  change compose partitionFunction traceFolds A A B (leftFamily₁ A (bordisms.ket partitionFunction
    (cylinders.cyl A s))) (bordisms.ket partitionFunction (cylinders.cyl A t)) =
    compose partitionFunction traceFolds A A B (leftFamily₂ A (bordisms.ket partitionFunction
      (cylinders.cyl A s))) (bordisms.ket partitionFunction (cylinders.cyl A t))
  rw [← multiplier_compose partitionFunction traceFolds hT, ← multiplier_compose partitionFunction traceFolds
    hW, compose_ket,
    ← cylinders.add A s t hs ht, add_comm s t, cylinders.add A t s ht hs, ← compose_ket partitionFunction
      traceFolds,
    multiplier_compose partitionFunction traceFolds hT, multiplier_compose partitionFunction traceFolds hW, he]

end

namespace CBU

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)
  {A B : Obj}

include symmetricLaws traceFolds

theorem post_eq_one_cylinder_iff (u v : boundaryOps.Iso A B) (t : ℝ) (ht : 0 < t) :
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) = bordisms.ket partitionFunction
      (boundaryOps.post v (cylinders.cyl A t)) ↔
    ∀ s, 0 < s → bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A s)) =
      bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A s)) := by
  constructor
  · intro h s _
    have he := inBicommutant_ext_one_cyl partitionFunction traceFolds cylinders
      (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction symmetricLaws.glue traceFolds u)
      (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction symmetricLaws.glue traceFolds v) t ht
      (by simpa only [symmetricLaws.ketBoundaryIsos.postFamily_ket] using h)
    rw [← symmetricLaws.ketBoundaryIsos.postFamily_ket, ← symmetricLaws.ketBoundaryIsos.postFamily_ket, he]
  · exact fun h => h t ht

theorem post_one_cylinder_iff (u : boundaryOps.Iso A A) (t : ℝ) (ht : 0 < t) :
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) = bordisms.ket partitionFunction
      (cylinders.cyl A t) ↔
    ∀ s, 0 < s → bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A s)) =
      bordisms.ket partitionFunction (cylinders.cyl A s) := by
  simpa only [symmetricLaws.posts.ident] using post_eq_one_cylinder_iff symmetricLaws partitionFunction
    traceFolds u (boundaryOps.ident A) t ht

end CBU
end Wormholes.TracePairingData
