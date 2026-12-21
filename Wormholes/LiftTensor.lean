module

public import Wormholes.LiftAlgebra
public import Wormholes.ProductLaws
public import Wormholes.TensorRepresentation

/-!
# Tensor compatibility of the lifted representation

For a supplied factorizing evolution realization, the lift of the actual
double-commutant product acts componentwise on pure tensors. The result
follows first on ranges of completed hom arrows, then on all vectors by
the strong convergence of positive cylinders. No finite-dimensionality
or density of states prepared from the empty boundary is assumed.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.EuclideanEvolution.Factorization

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {disjointUnion : bordisms.TensorData}
  (V : Factorization evolution disjointUnion) (partialComposition : disjointUnion.PartialComposition)
    (gluing : partialComposition.Gluing)
  (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData.{h,hb,e} A B)
  {A B C E X Y : Obj}
  {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}

/-- The lifted product acts componentwise on the ranges of arbitrary
completed hom arrows. -/
theorem lift_product_action (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (hW : InBicommutant partitionFunction traceFolds leftFamily₂)
    (f : bordisms.HSHom partitionFunction X A) (g : bordisms.HSHom partitionFunction Y C)
      (x : evolution.stateSpace X) (y : evolution.stateSpace Y) :
    lift K (partialComposition.product_inBicommutant partitionFunction traceFolds cylinders gluing hT hW)
        (V.pure A C ((K X A).action f x) ((K Y C).action g y)) =
      V.pure B E (lift K hT ((K X A).action f x))
        (lift K hW ((K Y C).action g y)) := by
  rw [← V.action_tensor K f g, lift_action, partialComposition.product_tensor partitionFunction traceFolds
    cylinders gluing hT hW,
    V.action_tensor, lift_action, lift_action]

/-- The lift of the double-commutant tensor product acts as the tensor
product of the lifted operators on every pure tensor. -/
theorem lift_product (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (hW : InBicommutant partitionFunction traceFolds leftFamily₂)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    lift K (partialComposition.product_inBicommutant partitionFunction traceFolds cylinders gluing hT hW)
      (V.pure A C x y) =
      V.pure B E (lift K hT x) (lift K hW y) := by
  have hl : Continuous (fun p : evolution.stateSpace A × evolution.stateSpace C =>
      lift K (partialComposition.product_inBicommutant partitionFunction traceFolds cylinders gluing hT hW)
        (V.pure A C p.1 p.2)) := by
    fun_prop
  have hr : Continuous (fun p : evolution.stateSpace A × evolution.stateSpace C =>
      V.pure B E (lift K hT p.1) (lift K hW p.2)) := by
    fun_prop
  have hc := (evolution.nondegenerate A x).prodMk_nhds (evolution.nondegenerate C y)
  apply tendsto_nhds_unique (hl.continuousAt.tendsto.comp hc)
  apply (hr.continuousAt.tendsto.comp hc).congr'
  apply Eventually.of_forall
  intro t
  simpa only [HomKetData.action_ket, Function.comp_apply] using
    (V.lift_product_action partialComposition gluing traceFolds K hT hW
      (bordisms.ket partitionFunction (cylinders.cyl A t)) (bordisms.ket partitionFunction (cylinders.cyl C
        t)) x y).symm

end Wormholes.TracePairingData.EuclideanEvolution.Factorization
