module

public import Wormholes.UnitaryIsoAction
public import Wormholes.QFTPrecomposition

/-!
# Strong limits of cylinders carrying an arbitrary boundary change
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

open Filter
open scoped Topology

universe h i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {boundaryOps : BoundaryOps.{i} kets} (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) {A B : Obj}

/-- Strong operator convergence on approach to zero from the right. -/
def StrongLimit (u : boundaryOps.Iso A B) (f : ℝ → bordisms.Hom A B) : Prop :=
  ∀ x : 𝒵.evolution.stateSpace A, Tendsto (fun t => 𝒵.evolution.op (f t) x)
    (𝓝[>] (0 : ℝ)) (𝓝 (𝒵.map u x))

theorem strongLimit_post (L : boundaryOps.BoundaryAction) (u : boundaryOps.Iso A B) :
    𝒵.StrongLimit u (fun t => boundaryOps.post u (cylinders.cyl A t)) := by
  intro x
  rw [𝒵.map_eq_relabel L u]
  exact 𝒵.evolution.tendsto_relabel L u x

theorem strongLimit_congr {f g : ℝ → bordisms.Hom A B} {u : boundaryOps.Iso A B}
    (h : 𝒵.StrongLimit u f) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) : 𝒵.StrongLimit u g := by
  intro x
  apply (h x).congr'
  filter_upwards [e] with t ht
  rw [ht]

/-- One may also use C_B(t) with the incoming boundary identification changed by u⁻¹. The two families need only have the same strong limit. -/
theorem strongLimit_pre (L : boundaryOps.BoundaryAction) (u : boundaryOps.Iso A B) :
    𝒵.StrongLimit u (fun t => boundaryOps.pre (L.inv u) (cylinders.cyl B t)) := by
  intro x
  apply (𝒵.evolution.nondegenerate B (𝒵.map u x)).congr'
  filter_upwards with t
  have h := 𝒵.pre_apply (L.inv u) (cylinders.cyl B t) (𝒵.map u x)
  rw [← 𝒵.comp,L.inv_comp,𝒵.ident] at h
  exact h.symm

/-- The action is forced even if only the small relabeled cylinders
are known. -/
theorem StrongLimit.unique {f : ℝ → bordisms.Hom A B} {u : boundaryOps.Iso A B}
    (h : 𝒵.StrongLimit u f) (V : 𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace B)
    (he : ∀ x, Tendsto (fun t => 𝒵.evolution.op (f t) x) (𝓝[>] (0 : ℝ)) (𝓝 (V x))) :
    V = 𝒵.map u :=
  LinearIsometryEquiv.ext fun x => tendsto_nhds_unique (he x) (h x)

end Wormholes.TracePairingData.FunctorialQFT
