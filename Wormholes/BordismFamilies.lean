module

public import Wormholes.Separability
public import Wormholes.BURegularEmbedding
public import Wormholes.BUQFTHilbert

/-!
# Continuity of kets and operators (Propositions B.4 and B.5)

For a family M(x) : ∅ → A assume that the closed bordism
M(x)† ∘ M(y) varies continuously in the pair (x,y). For M(x) : A → B
the corresponding hypothesis concerns tr_Bord(M(x)† ∘ M(y)).
Axiom 4.4 gives continuity after applying ζ. The inner product
then gives norm continuity of |M(x)⟩. We deduce operator norm
continuity in the baby universe category and in each functorial QFT.

The proof of Theorem 1.1 from 𝓧 needs only continuity of
S¹_β × B = tr_Bord(C_B(β)) for β > 0. That continuity is proved
by gluing in SourceThermal.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {X : Type*} [TopologicalSpace X] {A B : Obj} (partitionFunction : PartitionFunction reflection)

/-- Proposition B.4 on any parameter space with continuous overlaps. -/
theorem PartitionFunction.continuous_preparations (m : X → reflection.Filling A)
    (glue : Continuous fun p : X × X => reflection.overlap (m p.1) (m p.2)) :
    Continuous fun x => (partitionFunction.kernel A).ket (m x) :=
  (partitionFunction.kernel A).continuous_ket_family m (partitionFunction.continuous_ζ.comp glue)

namespace TracePairingData

variable (m : X → bordisms.Hom A B)
  (glue : Continuous fun p : X × X => bordisms.tracePairing (m p.1) (m p.2))

include glue in
theorem continuous_ket_bordisms :
    Continuous fun x => bordisms.ket partitionFunction (m x) := by
  apply (bordisms.homKernel partitionFunction A B).continuous_ket_family m
  simp only [bordisms.homKernel_value]
  exact partitionFunction.continuous_ζ.comp glue

universe w
open scoped CBU

include glue in
/-- Proposition B.5 in the operator norm in the completed category. -/
theorem CBU.continuous_regular_bordisms (traceFolds : bordisms.TraceFolds) :
    Continuous fun x => regularMap.{w} partitionFunction traceFolds A B (bordisms.ket partitionFunction (m x)) :=
  (regularMap.{w} partitionFunction traceFolds A B).continuous.comp (continuous_ket_bordisms partitionFunction
    m glue)

namespace FunctorialQFT

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction}
    (𝒵 : FunctorialQFT boundaryOps partitionFunction)
  (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws)

include L twistLaws

/-- A change in the ket controls the change in every realization,
uniformly over the candidate theories. -/
theorem op_dist_le_ket_dist (f g : bordisms.Hom A B) :
    dist (𝒵.evolution.op f) (𝒵.evolution.op g) ≤ dist (bordisms.ket partitionFunction f)
      (bordisms.ket partitionFunction g) := by
  let c : bordisms.Hom A B →₀ ℂ := Finsupp.single f 1 - Finsupp.single g 1
  have h := (𝒵.norm_linearExtension L twistLaws c).trans_le
    (vNOfHS_norm_le partitionFunction L.presentation.traceFolds _)
  simpa only [c, map_sub, Finsupp.linearCombination_single, PositiveKernel.embed_single,
    one_smul, dist_eq_norm] using h

include glue in
/-- The operators of every QFT vary continuously in norm. -/
theorem continuous_op_family : Continuous fun x => 𝒵.evolution.op (m x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := Metric.tendsto_nhds.mp ((continuous_ket_bordisms partitionFunction m glue).continuousAt (x :=
    x)).tendsto ε hε
  exact h.mono fun y hy => (𝒵.op_dist_le_ket_dist L twistLaws (m y) (m x)).trans_lt hy

end FunctorialQFT
end TracePairingData
end Wormholes
