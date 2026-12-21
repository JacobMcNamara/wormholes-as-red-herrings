module

public import Wormholes.QFTIsoOperations

/-!
# Automorphisms of a unitary functorial QFT (Theorem 1.1(c))

The action on unitary isomorphisms u of spatial 𝓧-manifolds is
determined by the operators of all bordisms, using (4.8). Thus the
equations defining the symmetry group already imply naturality for u.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT
universe h h' h'' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  {𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction} {𝒵₂ : FunctorialQFT.{h'} boundaryOps
    partitionFunction} {𝒵₃ : FunctorialQFT.{h''} boundaryOps partitionFunction}

open Filter

/-- An intertwiner for all bordisms intertwines the maps assigned to u. -/
theorem comparison_map (e : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) {A B : Obj}
    (u : boundaryOps.Iso A B) (x : 𝒵₁.evolution.stateSpace A) :
    e.app B (𝒵₁.map u x) = 𝒵₂.map u (e.app A x) := by
  apply tendsto_nhds_unique
    ((e.app B).continuous.continuousAt.tendsto.comp
      ((𝒵₁.map u).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate A x)))
  apply ((𝒵₂.map u).continuous.continuousAt.tendsto.comp (𝒵₂.evolution.nondegenerate A (e.app A x))).congr'
  refine Eventually.of_forall fun t => ?_
  simpa only [𝒵₁.post,𝒵₂.post,Function.comp_apply] using
    (e.natural A B (boundaryOps.post u (cylinders.cyl A t)) x).symm

theorem compatible_iff (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) (u : ∀ A,
    𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.evolution.symmetrySystem 𝒵₁.toQFTWithBilinearTensorMap.gradedTensor.constraints).Compatible u ↔
      𝒵₁.toQFTWithBilinearTensorMap.Preserves 𝒵₁.toQFTWithBilinearTensorMap u := by
  refine (𝒵₁.toQFTWithBilinearTensorMap.gradedTensor.compatible_iff u).trans ?_
  constructor
  · rintro ⟨hv, hn, he, ht⟩
    exact ⟨hv, hn, fun _ _ v x => comparison_map (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₁) ⟨u,hv,hn⟩ v x, he, ht⟩
  · intro h
    exact ⟨h.preservesUnit,h.natural,h.even,h.tensor⟩

def autIso (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) : 𝒵₁.Aut ≃ 𝒵₁.Iso 𝒵₁ where
  toFun g := ⟨g.val, (𝒵₁.compatible_iff g.val).mp g.property⟩
  invFun e := ⟨e.val, (𝒵₁.compatible_iff e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem continuous_action_apply (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    Continuous (fun g : 𝒵₁.Aut => 𝒵₁.action A g x) :=
  (𝒵₁.evolution.symmetrySystem 𝒵₁.toQFTWithBilinearTensorMap.gradedTensor.constraints).continuous_operator_apply A x

theorem continuous_action_inv (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    Continuous (fun g : 𝒵₁.Aut => 𝒵₁.action A g⁻¹ x) :=
  (𝒵₁.evolution.symmetrySystem 𝒵₁.toQFTWithBilinearTensorMap.gradedTensor.constraints).continuous_operator_symm_apply A x

theorem continuous_toAut {T : Type*} [TopologicalSpace T] (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction)
    (f : T → 𝒵₁.Aut)
    (hf : ∀ A (x : 𝒵₁.evolution.stateSpace A), Continuous (fun t => 𝒵₁.action A (f t) x))
    (hi : ∀ A (x : 𝒵₁.evolution.stateSpace A), Continuous (fun t => 𝒵₁.action A (f t)⁻¹ x)) :
    Continuous f := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨b,A,x⟩
  cases b
  · exact hf A x
  · exact hi A x

end Wormholes.TracePairingData.FunctorialQFT
