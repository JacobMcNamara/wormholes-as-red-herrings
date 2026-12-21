module

public import Wormholes.TannakaCoefficients
public import Wormholes.TannakaMultiplier
public import Wormholes.BUQFTHilbertExtension
public import WStar.HilbertActionContinuous
public import SuperHilbert.CoefficientDensity

/-!
# The continuous action of the full symmetry group on the completion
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

local notation "𝒟" => CBUvN bordisms partitionFunction identities.traceFolds
local notation "𝒵ᵛᴺ" => EuclideanEvolution.qftOnVn identities.traceFolds 𝒵.presentation

/-- The normal representation of the double commutant realized on the
same Hilbert spaces as the original QFT. -/
abbrev symmetryExtension :=
  WStar.Extension CBU.presentation WStar.Hilbert.presentation CBU.embedding.{h} (𝒵ᵛᴺ)

theorem exists_symmetryExtension : Nonempty 𝒵.symmetryExtension := by
  obtain ⟨E,_⟩ := EuclideanEvolution.universal_hilbertExtension identities.traceFolds 𝒵.presentation
  let J := E.toExtension (EuclideanEvolution.hilbertBordismFunctor_bounded identities.traceFolds 𝒵.presentation)
    𝒵.evolution.hilbertBordismFunctor_nondegenerate
  refine ⟨{
    functor := E.functor
    normal := E.normal
    restriction := NatIso.ofComponents (fun V => E.restriction V.obj) ?_
    unitary := fun V => E.unitary V.obj }⟩
  intro V W f
  rw [← EuclideanEvolution.vNExtension_map_qftOnVn identities.traceFolds 𝒵.presentation f]
  exact J.restriction.hom.naturality f

def actionOnVn (V : 𝒟) :
    𝒵.Aut →* ((𝒵ᵛᴺ).obj V ≃ₗᵢ[ℂ] (𝒵ᵛᴺ).obj V) := 𝒵.unitaryAction V.obj

theorem actionOnVn_natural {V W : 𝒟} (f : V ⟶ W) (g : 𝒵.Aut) (x : (𝒵ᵛᴺ).obj V) :
    (𝒵ᵛᴺ).map f (𝒵.actionOnVn V g x) = 𝒵.actionOnVn W g ((𝒵ᵛᴺ).map f x) :=
  equivariant_lift f.property g x

theorem actionOnVn_full (V W : 𝒟) (T : (𝒵ᵛᴺ).obj V →L[ℂ] (𝒵ᵛᴺ).obj W)
    (hT : ∀ g x, T (𝒵.actionOnVn V g x) = 𝒵.actionOnVn W g (T x)) :
    ∃ f : V ⟶ W, (𝒵ᵛᴺ).map f = T :=
  ((equivariant_iff (𝒵 := 𝒵) (A := V.obj) (B := W.obj)).mp hT).exists

theorem actionOnVn_continuous (V : 𝒟) (x : (𝒵ᵛᴺ).obj V) :
    Continuous fun g => 𝒵.actionOnVn V g x :=
  𝒵.coefficients.continuous V.obj x

variable {𝒵} (E : 𝒵.symmetryExtension)

def completedAction (V : CBU.{h} bordisms partitionFunction identities.traceFolds) :
    𝒵.Aut →* (E.functor.obj V ≃ₗᵢ[ℂ] E.functor.obj V) :=
  E.liftedAction CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural V

theorem completedAction_natural {V W : CBU.{h} bordisms partitionFunction identities.traceFolds}
    (f : V ⟶ W) (g : 𝒵.Aut) (x : E.functor.obj V) :
    E.functor.map f (completedAction E V g x) = completedAction E W g (E.functor.map f x) :=
  E.liftedAction_natural CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural f g x

theorem completedAction_continuous (V : CBU.{h} bordisms partitionFunction identities.traceFolds)
    (x : E.functor.obj V) :
    Continuous fun g => completedAction E V g x :=
  E.continuous_liftedAction CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural
    𝒵.actionOnVn_continuous V x

theorem completedAction_restriction (V : 𝒟) (g : 𝒵.Aut) (x : 𝒵.evolution.stateSpace V.obj) :
    completedAction E (CBU.embedding.obj V) g (E.restrictionUnitary V x) =
      E.restrictionUnitary V (𝒵.action V.obj g x) :=
  E.restriction_intertwines CBU.embedding_generates 𝒵.actionOnVn 𝒵.actionOnVn_natural V g x

end Wormholes.TracePairingData.Realization
