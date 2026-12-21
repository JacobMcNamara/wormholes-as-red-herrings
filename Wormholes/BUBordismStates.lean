module

public import Wormholes.BUBordismThermal
public import Wormholes.QFTComparison
import Wormholes.TFDCylinderInjective
import Wormholes.ActionFaithful

/-!
# Vanishing of QFT state spaces in nonzero bordism degree under ER = EPR

For β > 0, Ĉ_B(β) is injective by non-degeneracy (4.8) and the cylinder
semigroup law. The ket identities imply that Ĉ_B(β) vanishes if its ket
vanishes in the universal construction. For a functorial QFT these
identities follow from the gluing and twist identities.
-/

@[expose] public section

namespace Wormholes.TracePairingData

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}

namespace EuclideanEvolution.HomKetData

variable {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {A : Obj}
  (K : evolution.HomKetData.{h,hb,e} A A)

include K in
theorem subsingleton_iff_thermal (s : ℝ) (hs : 0 < s) :
    Subsingleton (evolution.stateSpace A) ↔ partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s)) =
      0 := by
  have hp := half_pos hs
  have h := bordisms.overlap partitionFunction (cylinders.cyl A (s / 2)) (cylinders.cyl A (s / 2))
  rw [tracePairing, cylinders.self A _ hp, ← cylinders.add A _ _ hp hp, add_halves] at h
  rw [← h, inner_self_eq_zero, ← K.action_eq_zero_iff, K.action_ket]
  constructor
  · intro hA
    exact ContinuousLinearMap.ext (fun _ => hA.elim _ _)
  · intro hA
    exact ⟨fun x y => evolution.cylinder_injective A _ hp (by rw [hA]; rfl)⟩

end EuclideanEvolution.HomKetData

namespace FunctorialQFT

variable (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

theorem subsingleton_iff_thermal (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws)
    (A : Obj) (s : ℝ) (hs : 0 < s) :
    Subsingleton (𝒵.evolution.stateSpace A) ↔ partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s)) =
      0 := by
  let K := QFTWithSpinStatistics.realization (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics
    L.isomorphismsOnCylinders twistLaws)
    L.isomorphismsOnCylinders
  exact (K.presentation A A).subsingleton_iff_thermal s hs

theorem subsingleton_of_factorization (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (h : CBU.ER_eq_EPR symmetricLaws.glue symmetricLaws.ketBoundaryIsos partitionFunction) {A : Obj}
      (ha : boundaryOps.bordismClass A ≠ 0) :
    Subsingleton (𝒵.evolution.stateSpace A) :=
  (𝒵.subsingleton_iff_thermal symmetricLaws.toGluingIdentities twistLaws A 1 zero_lt_one).mpr
    (CBU.ER_eq_EPR.thermal_zero symmetricLaws unitorLaws symmetricLaws.presentation.traceFolds h ha 1
      zero_lt_one)

end FunctorialQFT

end Wormholes.TracePairingData
