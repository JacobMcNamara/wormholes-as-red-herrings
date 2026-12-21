module

public import Wormholes.TannakaExtension
public import WStar.HilbertSymmetryRealization
public import Wormholes.BUCompletion

/-!
# Concrete reconstruction for the baby universe category
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction) {A B C V : Obj}

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

open CategoryTheory TauCeti
open scoped CBU CBUvN


variable {𝒵} (E : 𝒵.symmetryExtension)

/-- Fullness on all completed objects for arbitrary bounded intertwiners. -/
theorem completedAction_full (V W : CBU.{h} bordisms partitionFunction identities.traceFolds)
    (T : E.functor.obj V →L[ℂ] E.functor.obj W)
    (hT : ∀ g x, T (completedAction E V g x) = completedAction E W g (T x)) :
    ∃ f : V ⟶ W, E.functor.map f = T :=
  E.full_liftedAction CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural
    𝒵.actionOnVn_full V W T hT

theorem completedAction_faithful : E.functor.Faithful :=
  E.faithful CBU.embedding_generates

variable {W : Type h} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Every strongly continuous unitary representation occurs, in the same
Hilbert universe. The orthogonal family needed to realize W is small
even if the category of boundary labels belongs to a larger universe. -/
theorem completedAction_realizes (σ : 𝒵.Aut →* (W ≃ₗᵢ[ℂ] W))
    (hσ : ∀ x, Continuous fun g => σ g x) :
    ∃ V : CBU.{h} bordisms partitionFunction identities.traceFolds, ∃ e : E.functor.obj V ≃ₗᵢ[ℂ] W,
      ∀ g x, e (completedAction E V g x) = σ g (e x) := by
  refine E.realize_liftedAction CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural
    𝒵.actionOnVn_full CBU.isCauchyComplete σ ?_
  have : CompactSpace 𝒵.Aut := 𝒵.compact_aut
  apply (𝒵.coefficients.intertwiner_dense σ hσ).mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro x ⟨i,T,hT,y,rfl⟩
  exact ⟨⟨i⟩,T,hT,y,rfl⟩

end Wormholes.TracePairingData.Realization
