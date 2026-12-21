module
public import Wormholes.ReversalOfEvenPairs
public import Wormholes.CylinderAntiunitary
public import Wormholes.CylinderMatrixLimit
public import Wormholes.CylinderReversals
public import Wormholes.CrossedContraction

/-!
# Recovering 𝒯̂_A from the kets of positive cylinders

Glue two cylinder kets, once exchanging the two copies of A and
once exchanging the two copies of Ā. For vectors of equal parity
the Koszul sign cancels the twist. The identities obtained by letting
the auxiliary cylinder parameters tend to zero determine the two
contractions of the cylinder ket. They give the antiunitary of (4.11)
and the formula for the matrix coefficients of N̂.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.KetBordisms
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution spatial partitionFunction cylinders)
    (V : evolution.GradedFactorization disjointUnion)

namespace CylinderReversals
variable {kets} (reversals : kets.CylinderReversals)

/-- The action on homogeneous tensors with an adjacent pair of
equal parity. These equations follow from spin–statistics and the
symmetry of super-Hilbert spaces in the application to a QFT. -/
structure TwistLaw : Prop where
  out : ∀ A r, 0 < r → kets.ExchangeCylindersLeft evolution V A r (evolution.op
    (reversals.exchangeCylindersLeft A r))
  bar : ∀ A r, 0 < r → kets.ExchangeCylindersRight evolution V A r (evolution.op
    (reversals.exchangeCylindersRight A r))

variable (hContractions : reversals.ContractionIdentities) (hUnit : reversals.UnitLaw evolution
  V.toFactorization)
  (hTwist : reversals.TwistLaw evolution V)

include hContractions hUnit hTwist in
theorem snake : kets.Snake evolution V.toFactorization := by
  have hsgr (A : Obj) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      evolution.op (cylinders.cyl A (r+s)) = (evolution.op (cylinders.cyl A r)).comp (evolution.op
        (cylinders.cyl A s)) := by
    rw [cylinders.add A r s hr hs, evolution.comp]
  constructor
  · intro A s t hs ht x y
    obtain ⟨T, hT⟩ := kets.exists_swap_out V A
    let q := (V.pure (disjointUnion.obj A (kets.bar A)) A).flip
    have hq : ∀ a w b v, inner ℂ (q a w) (q b v) = inner ℂ a b * inner ℂ w v := by
      intro a w b v
      simp only [q, ContinuousLinearMap.flip_apply, V.pure_inner, mul_comm]
    have H := inner_cylinder_limit (fun r => evolution.op (cylinders.cyl A r)) (hsgr A)
      (evolution.nondegenerate A)
      q (kets.cylinderState evolution A) (kets.continuous_cylinderState evolution A)
      (fun r => evolution.op (reversals.exchangeCylindersLeft A r)) T
      (fun r u hr hu => kets.exchangeCylindersLeft_ketBordism evolution V A T hT r u hr hu _ (hTwist.out A r hr))
      (reversals.inner_insertLeft evolution V.toFactorization hContractions hUnit A) s t hs ht y x
    rw [inner_cross_eq_inner_ketJ (V.pure A (kets.bar A))
      (fun a b c d => V.pure_inner _ _ a c b d) (V.pure_dense _ _) q hq T hT] at H
    rw [← ContinuousLinearMap.adjoint_inner_left, ← evolution.adjoint, cylinders.self _ _ (add_pos hs ht)] at H
    exact H
  · intro A s t hs ht x y
    obtain ⟨T, hT⟩ := kets.exists_swap_bar V A
    let q := V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))
    have H := inner_cylinder_limit (fun r => evolution.op (cylinders.cyl (kets.bar A) r))
      (hsgr (kets.bar A)) (evolution.nondegenerate (kets.bar A))
      q (kets.cylinderState evolution A) (kets.continuous_cylinderState evolution A)
      (fun r => evolution.op (reversals.exchangeCylindersRight A r)) T
      (fun r u hr hu => kets.exchangeCylindersRight_ketBordism evolution V A T hT r u hr hu _
        (hTwist.bar A r hr))
      (reversals.inner_insertRight evolution V.toFactorization hContractions hUnit A) s t hs ht y x
    rw [inner_cross_eq_inner_ketK (V.pure A (kets.bar A))
      (fun a b c d => V.pure_inner _ _ a c b d) (V.pure_dense _ _) q
      (fun a b c d => V.pure_inner _ _ a c b d) T hT] at H
    rw [← ContinuousLinearMap.adjoint_inner_left, ← evolution.adjoint, cylinders.self _ _ (add_pos hs ht)] at H
    exact H

/-- Express the matrix coefficients of N̂ using |N⟩ and 𝒯̂_A. -/
def presentation (A B : Obj) : evolution.HomKetData A B :=
  kets.realization evolution V.toFactorization (reversals.snake evolution V hContractions hUnit hTwist) A B

end CylinderReversals
end Wormholes.TracePairingData.KetBordisms
