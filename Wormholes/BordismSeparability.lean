module

public import Wormholes.CollarSeparability
public import Wormholes.BordismAxioms
public import Wormholes.BordismTheorem
public import Wormholes.TannakaAction

/-!
# Separability in categorical reconstruction

For the universal space only the algebraic scalar axioms and cuttable
positive cylinders are needed. For every full theory, one compact
injective self-adjoint cylinder has dense range.
-/

@[expose] public noncomputable section

namespace Wormholes

open TopologicalSpace

namespace TracePairingData.QFTWithCylinderIdentities

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders₁ :
    bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders₁} {partitionFunction : PartitionFunction reflection}
    {cylinderIsos : CylindersWithIsomorphisms kets}

theorem separable (𝒵 : QFTWithCylinderIdentities cylinderIsos partitionFunction) (A : Obj) :
    SeparableSpace (𝒵.evolution.stateSpace A) := by
  let T := 𝒵.evolution.op (cylinders₁.cyl A 1)
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr (𝒵.evolution.cylinder_injective A 1 one_pos)
  have ha : T.adjoint = T := by
    unfold T
    rw [← 𝒵.evolution.adjoint, cylinders₁.self A 1 one_pos]
  have hd : Dense (Set.range T) := by
    change Dense (T.range : Set (𝒵.evolution.stateSpace A))
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
      ContinuousLinearMap.orthogonal_range, ha, hk, Submodule.bot_orthogonal_eq_top]
  exact hd.isSeparable_iff.mp (isSeparable_range_of_compact (𝒵.compact_op _))

end TracePairingData.QFTWithCylinderIdentities

open CategoryTheory Spatial Spatial.Germ.Outward
universe y w u v i j

namespace UnitaryBordism

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} {ζ : unitaryBordisms.Closed → ℂ}

namespace Cylinders

variable (cylinders₂ : unitaryBordisms.Cylinders)

/-- Folding concerns only label equalities. The indiscrete topology on
closed labels discharges the unused topological argument independently
of the chosen partition function. -/
def algebraicTraceFolds : unitaryBordisms.bordisms.tracePairingData.TraceFolds :=
  let _ : TopologicalSpace unitaryBordisms.Closed := ⊤
  let ht : cylinders₂.Thermal := fun _ => continuous_top.continuousOn
  (cylinders₂.diagrams ht).laws.toGluingIdentities.presentation.traceFolds

include cylinders₂ in
/-- Any partition function on these data gives a separable preparation space.
This does not require continuity of β ↦ tr_Bord C_A(β). -/
theorem separable_partition [TopologicalSpace unitaryBordisms.Closed]
    (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection) (A : Boundary.{w} Component) :
    SeparableSpace (partitionFunction.kernel A).Hilbert :=
  cylinders₂.toCylinders.separable_of_collars partitionFunction cylinders₂.algebraicTraceFolds A

include cylinders₂ in
/-- Proposition B.6 from collars alone, without any source topology,
countability of topologies, or continuity of the thermal partition function. -/
theorem separable_universal (h : unitaryBordisms.ScalarAxioms ζ) (A : Boundary.{w} Component) :
    SeparableSpace (h.kernel A).Hilbert := by
  let _ : TopologicalSpace unitaryBordisms.Closed := ⊥
  let hz : unitaryBordisms.Axioms ζ := ⟨h, continuous_bot⟩
  exact cylinders₂.separable_partition hz.partition A

variable [TopologicalSpace unitaryBordisms.Closed] {cylinders₂} {ht : cylinders₂.Thermal}
  {partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection}

/-- Full state spaces, including charged states, are separable. -/
theorem separable_theory (𝒵 : cylinders₂.Theory.{y} ht partitionFunction) (A : Boundary.{w} Component) :
    SeparableSpace (𝒵.evolution.stateSpace A) :=
  (𝒵.analyticModel (cylinders₂.diagrams ht).laws (cylinders₂.geometry
    ht)).toQFTWithCylinderIdentities.separable A

end Cylinders
end UnitaryBordism
end Wormholes
